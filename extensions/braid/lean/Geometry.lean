module
public import Tile
@[expose] public section

/-! Geometry of the staggered tiling of the whole integer lattice.
The horizontal period is 8 and the vertical period is 9.
The proof applies to all origins, including negative coordinates. -/
namespace Braid
open Contacts

abbrev Point := Int × Int
abbrev Key := Int × Int

def tile (p : Point) : Key :=
  let a := p.1 / 4
  (a, (p.2 - 4 * (a % 2)) / 9)

def cell (p : Point) : Nat :=
  let a := p.1 / 4
  let q := (p.2 - 4 * (a % 2)) % 9
  (p.1 % 4 + 4 * (if a % 2 = 0 then q else 8 - q)).toNat

def place (t : Key) (i : Nat) : Point :=
  (4 * t.1 + i % 4, 9 * t.2 +
     if t.1 % 2 = 0 then (i : Int) / 4 else 12 - (i : Int) / 4)

theorem cell_lt (p : Point) : cell p < 36 := by
  unfold cell
  dsimp only
  split <;> omega

theorem locate (t : Key) {i : Nat} (h : i < 36) :
    tile (place t i) = t ∧ cell (place t i) = i := by
  rcases t with ⟨a,b⟩
  simp only [tile,cell,place,Prod.mk.injEq]
  split <;> split <;> omega

theorem reconstruct (p : Point) : place (tile p) (cell p) = p := by
  rcases p with ⟨x,y⟩
  simp only [tile,cell,place,Prod.mk.injEq]
  split <;> omega

def shift (v p : Point) : Point := (p.1 + 8*v.1,p.2 + 9*v.2)
def moveTile (v : Point) (t : Key) : Key := (t.1+2*v.1,t.2+v.2)

theorem tile_shift (v p : Point) : tile (shift v p) = moveTile v (tile p) := by
  simp only [tile,shift,moveTile,Prod.mk.injEq]
  omega

theorem cell_shift (v p : Point) : cell (shift v p) = cell p := by
  have a : (p.1 + 8*v.1) / 4 % 2 = p.1 / 4 % 2 := by omega
  simp only [cell,shift,a]
  by_cases r : p.1 / 4 % 2 = 0 <;> simp only [r,ite_true,ite_false] <;> omega

inductive Dir | horizontal | vertical | rising | falling
  deriving DecidableEq

def length : Dir → Nat
  | .vertical => 8
  | _ => 7

def step (p : Point) (d : Dir) (i : Nat) : Point :=
  match d with
  | .horizontal => (p.1 + i,p.2)
  | .vertical   => (p.1,p.2 + i)
  | .rising     => (p.1 + i,p.2 + i)
  | .falling    => (p.1 + i,p.2 - i)

def segment (p : Point) (d : Dir) : List Point :=
  (List.range (length d)).map (step p d)

theorem mem_segment {q p d} :
    q ∈ segment p d ↔ ∃ i < length d, step p d i = q := by
  simp [segment]

theorem step_shift (v p : Point) (d : Dir) (i : Nat) :
    step (shift v p) d i = shift v (step p d i) := by
  cases d <;> apply Prod.ext <;> simp only [step,shift] <;> first | rfl | omega

/-- One target in a single tile is a subset of the actual segment. -/
def Covered (xs : List Point) :=
  ∃ t e, e ∈ targets ∧ ∀ i, Has e i → ∃ q ∈ xs, tile q = t ∧ cell q = i

def fragment (xs : List Point) (t : Key) : Nat :=
  cardMask ((xs.filter fun q => tile q == t).map cell)

theorem has_fragment {xs t i} :
    Has (fragment xs t) i ↔ ∃ q ∈ xs, tile q = t ∧ cell q = i := by
  simp only [fragment,cardMask,has_support,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨_,⟨q,⟨h,tq⟩,rfl⟩,rfl⟩,hi⟩
    exact ⟨q,h,tq,has_bit.mp hi⟩
  · rintro ⟨q,h,tq,rfl⟩
    exact ⟨_,⟨_,⟨q,⟨h,tq⟩,rfl⟩,rfl⟩,has_bit.mpr rfl⟩

def hit (xs : List Point) : Bool :=
  xs.any fun p => White.fit targets (fragment xs (tile p))

theorem hit_sound {xs} (h : hit xs = true) : Covered xs := by
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  obtain ⟨e,he,sub⟩ := White.fit_iff.mp hp
  exact ⟨tile p,e,he,fun i hi => has_fragment.mp (sub i hi)⟩

def square (d : Dir) : Bool :=
  (List.range 8).all fun x =>
    (List.range 9).all fun y => hit (segment (x,y) d)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem square_ok (d : Dir) : square d = true := by
  cases d <;> decide +kernel

theorem periodic {p d} (h : Covered (segment p d)) (v : Point) :
    Covered (segment (shift v p) d) := by
  obtain ⟨t,e,he,k⟩ := h
  refine ⟨moveTile v t,e,he,fun i hi => ?_⟩
  obtain ⟨q,hq,r,s⟩ := k i hi
  refine ⟨shift v q,?_,by rw [tile_shift,r],by rw [cell_shift,s]⟩
  obtain ⟨j,hj,rfl⟩ := mem_segment.mp hq
  exact mem_segment.mpr ⟨j,hj,step_shift _ _ _ _⟩

theorem all_lines (p : Point) (d : Dir) : Covered (segment p d) := by
  let x := (p.1 % 8).toNat
  let y := (p.2 % 9).toNat
  have hx : x ∈ List.range 8 := List.mem_range.mpr (by unfold x; omega)
  have hy : y ∈ List.range 9 := List.mem_range.mpr (by unfold y; omega)
  have h := hit_sound (List.all_eq_true.mp (List.all_eq_true.mp (square_ok d) x hx) y hy)
  have eq : shift (p.1/8,p.2/9) (x,y) = p := by
    apply Prod.ext <;> simp only [shift,x,y] <;> omega
  exact eq ▸ periodic h (p.1/8,p.2/9)

#print axioms all_lines
end Braid
