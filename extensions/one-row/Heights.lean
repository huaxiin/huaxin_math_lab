import Book
import StripGeometry
open Relay Relay.Mark
namespace StripBook.Higher

abbrev Cell (n : Nat) := Int × Fin n

variable {n : Nat}

def grid (p : Board (Cell n)) : StripGeometry.Board :=
  fun x y => ∃ t : Fin n, y = (t.val : Int) ∧ p (x,t) = black

def encode (c : Cell n) : Int × Nat := (c.1 / 4,(c.1 % 4).toNat + 4*c.2.val)

theorem unique (i j : Cell n) (h : encode i = encode j) : i = j := by
  rcases i with ⟨x,i⟩
  rcases j with ⟨y,j⟩
  simp only [encode,Prod.mk.injEq] at h
  have xeq : x = y := by omega
  have ieq : i = j := Fin.ext (by omega)
  rw [xeq,ieq]

theorem locate (n : Nat) (p : Board (Int × Nat)) (k x y : Int) (hx : StripGeometry.inside 4 x)
    (h : StripGeometry.tile (grid (n := n) (p ∘ encode)) k x y) :
    StripGeometry.inside n y ∧ p (k,x.toNat + 4*y.toNat) = black := by
  obtain ⟨a,rfl,r⟩ := h
  unfold StripGeometry.inside at *
  have e : encode (4*k+x,a) = (k,x.toNat + 4*((a.val : Int).toNat)) := by
    simp only [encode,Prod.mk.injEq]
    constructor <;> omega
  exact ⟨by omega,by simpa only [Function.comp_apply,e] using r⟩

theorem onTile (p : Board (Int × Nat)) (k : Int)
    (no : ¬ bad (tile n) (fun i => p (k,i))) :
    StripGeometry.FourSafe (StripGeometry.tile (grid (n := n) (p ∘ encode)) k) := by
  constructor
  · intro y d hd line
    have run (i : Nat) (hi : i<4) :=
      locate n p k i (y+d*i) (by unfold StripGeometry.inside; omega)
         (line i (by unfold StripGeometry.inside; omega))
    have lo := (run 0 (by decide)).1
    have up := (run 3 (by decide)).1
    unfold StripGeometry.inside at lo up
    have make (f : Nat → Nat) (mem : ((List.range 4).map (fun i => i + 4*f i)) ∈ tile n)
        (eq : ∀ i : Nat, i < 4 → (y + d*i).toNat = f i) : False := by
      apply no
      refine ⟨_,mem,?_⟩
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have a := List.mem_range.mp hi
      simpa only [Int.toNat_natCast,eq i a] using (run i a).2
    rcases hd with e|e|e <;> subst d <;> simp at lo up
    · apply make (fun i => (y-3).toNat + 3 - i)
      · simp only [tile,List.mem_append]
        exact .inl (.inr (List.mem_map.mpr ⟨(y-3).toNat,List.mem_range.mpr (by omega),rfl⟩))
      · intro i hi; simp; omega
    · apply make (fun _ => y.toNat)
      · simp only [tile,List.mem_append]
        exact .inl (.inl (.inl (List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr (by omega),rfl⟩)))
      · intro i hi; simp
    · apply make (fun i => y.toNat + i)
      · simp only [tile,List.mem_append]
        exact .inl (.inl (.inr (List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr (by omega),rfl⟩)))
      · intro i hi; simp; omega
  · intro x y hx line
    have run (i : Nat) (hi : i<7) :=
      locate n p k x (y+i) hx (line i (by unfold StripGeometry.inside; omega))
    have lo := (run 0 (by decide)).1
    have up := (run 6 (by decide)).1
    unfold StripGeometry.inside at lo up hx
    apply no
    let g := (List.range 7).map fun i => x.toNat + 4*(y.toNat+i)
    refine ⟨g,?_,?_⟩
    · unfold tile
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨x.toNat,List.mem_range.mpr (by omega),List.mem_map.mpr
          ⟨y.toNat,List.mem_range.mpr (by omega),rfl⟩⟩))
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have r := (run i (List.mem_range.mp hi)).2
      rwa [show (y + (i : Int)).toNat = y.toNat+i by omega] at r

def unsafeStrip (p : Board (Cell n)) : Prop := ¬ StripGeometry.StripSafe (grid p)

theorem monotone : BlackMono (unsafeStrip (n := n)) := by
  intro p q le u v
  have move (x y) (h : grid p x y) : grid q x y := by
    obtain ⟨t,ht,b⟩ := h
    exact ⟨t,ht,le _ b⟩
  exact u ⟨fun x y d hd run => v.across x y d hd (fun i hi => move _ _ (run i hi)),
    fun x y run => v.vertical x y (fun i hi => move _ _ (run i hi))⟩

def RealDefense (n : Nat) : Prop :=
  ∃ I : Board (Cell n) → Prop, I (fun _ => free) ∧
    (∀ p, I p → StripGeometry.StripSafe (grid p)) ∧
    (∀ p, I p → ∀ x, p x = free → ∃ q, I q ∧ Full p x q)

theorem finish (h : Wins (tile n)) : RealDefense n := by
  have cells : Defends (unsafeStrip (n := n)) := by
    refine restrict encode unique ?_
      (simultaneous (fun _ : Int => bad (tile n)) (fun _ => h))
    intro p u
    apply Classical.byContradiction
    intro no
    exact u (StripGeometry.seven _ (fun k => onTile p k (fun e => no ⟨k,e⟩)))
  obtain ⟨I,i,hp,t⟩ := noPass monotone cells
  exact ⟨I,i,fun p a => Classical.byContradiction (hp p a),t⟩

/-- Restrict ordinary bricks to an initial interval of their rows. -/
theorem subTile {m n : Nat} (h : m ≤ n) {g : List Nat} (mem : g ∈ tile m) :
    g ∈ tile n := by
  simp only [tile,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range] at *
  rcases mem with ((⟨y,hy,e⟩ | ⟨y,hy,e⟩) | ⟨y,hy,e⟩) | ⟨x,hx,y,hy,e⟩
  · exact .inl (.inl (.inl ⟨y,by omega,e⟩))
  · exact .inl (.inl (.inr ⟨y,by omega,e⟩))
  · exact .inl (.inr ⟨y,by omega,e⟩)
  · exact .inr ⟨x,hx,y,by omega,e⟩

theorem down {m n : Nat} (le : m ≤ n) (h : Wins (tile n)) : Wins (tile m) := by
  obtain ⟨I,c⟩ := h
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,v⟩
  exact c.safe p hp ⟨g,subTile le hg,v⟩

def endBlock (n : Nat) : Family :=
  tile n ++ ((List.range 4).map fun x => (List.range 4).map fun y => x + 4*y) ++
  [[1,4],[2,5,8],[1,6,11]]

#print axioms finish
#print axioms down
end StripBook.Higher


