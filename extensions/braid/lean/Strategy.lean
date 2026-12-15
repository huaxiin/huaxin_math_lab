module
public import Geometry

@[expose] public section
/-! Simulation on the physical board. Lists store the finite history of each
colour, most recent stone first. In particular neither colour can pass.
Reachability will require only legality of the Black moves. -/
namespace Braid
open Contacts

def Free (B W : List Point) (p : Point) := p ∉ B ∧ p ∉ W
def Fresh (B W : List Point) (t : Key) :=
  ∀ p, tile p = t → Free B W p
def Miss (L : List Point) (t : Key) (e : Nat) :=
  ∀ p ∈ L, tile p = t → ¬ Has e (cell p)

/-- Each target not blocked by a real White stone still needs all the cells
of some virtual target. Extra White stones impose no obligation. -/
def Covers (B W : List Point) (t : Key) (g : Game) :=
  ∀ e ∈ targets, Miss W t e → ∃ d ∈ g, Sub d e ∧ Miss B t d

structure Inv (B W : List Point) : Prop where
  separate : ∀ p ∈ B, p ∉ W
  guards : ∀ t, ∃ g, Safe g ∧ Covers B W t g

def Unwon (B : List Point) :=
  ∀ p d, ¬ ∀ i < length d, step p d i ∈ B

theorem fresh_covers {B W t} (h : Fresh B W t) : Covers B W t targets :=
  fun e he _ => ⟨e,he,sub_refl e,fun p hp eq => False.elim ((h p eq).1 hp)⟩

theorem start (s : Safe targets) : Inv [] [] :=
  ⟨by simp,fun _ => ⟨targets,s,fresh_covers (by simp [Fresh,Free])⟩⟩

theorem same_location {p q} (ht : tile p = tile q) (hc : cell p = cell q) :
    p = q := by
  calc
    p = place (tile p) (cell p) := (reconstruct p).symm
    _ = place (tile q) (cell q) := by rw [ht,hc]
    _ = q := reconstruct q

theorem Inv.blocks {B W} (v : Inv B W) {xs : List Point} (h : Covered xs) :
    ¬ ∀ q ∈ xs, q ∈ B := by
  intro win
  obtain ⟨t,e,he,seg⟩ := h
  have inside : ∀ i, Has e i → ∃ q ∈ B, tile q = t ∧ cell q = i := by
    intro i hi
    obtain ⟨q,hq,a,b⟩ := seg i hi
    exact ⟨_,win q hq,a,b⟩
  have clear : Miss W t e := by
    intro w hw tw ew
    obtain ⟨q,hq,a,b⟩ := inside _ ew
    exact v.separate q hq (same_location (tw.trans a.symm) b.symm ▸ hw)
  obtain ⟨g,sg,cg⟩ := v.guards t
  obtain ⟨r,hr,u,z⟩ := cg e he clear
  have eq : r = 0 := by
    apply sub_zero
    intro i hi
    obtain ⟨q,hq,a,b⟩ := inside i (u i hi)
    exact False.elim (z q hq a (b.symm ▸ hi))
  exact hold_now (sg 0) (eq ▸ hr)

theorem Inv.unwon {B W} (v : Inv B W) : Unwon B := by
  intro p d win
  apply v.blocks (all_lines p d)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hq
  exact win i hi

theorem exists_free (B W : List Point) : ∃ p, Free B W p := by
  have aux : ∀ L : List Point, ∃ x : Int, ∀ p ∈ L, p.1 < x := by
    intro L
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons a L ih =>
      obtain ⟨x,h⟩ := ih
      refine ⟨max x (a.1 + 1),fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl|hp
      · omega
      · have := h p hp
        omega
  obtain ⟨x,h⟩ := aux (B ++ W)
  have no : (x,0) ∉ B ++ W := fun h' => Int.lt_irrefl _ (h _ h')
  exact ⟨(x,0),fun a => no (List.mem_append_left _ a),
                 fun a => no (List.mem_append_right _ a)⟩

/-- If the virtual reply addresses a free cell of the tile, use it.
Otherwise stay within the tile whenever it has any free cell at all. -/
def Realizes (B W : List Point) (t : Key) (i : Nat) (p : Point) :=
  Free B W p ∧
  (i < 36 → Free B W (place t i) → p = place t i) ∧
  ((∃ q, Free B W q ∧ tile q = t) → tile p = t)

theorem pick (B W : List Point) (t : Key) (i : Nat) :
    ∃ p, Realizes B W t i p := by
  by_cases h : i < 36 ∧ Free B W (place t i)
  · exact ⟨_,h.2,fun _ _ => rfl,fun _ => (locate t h.1).1⟩
  have skip : ∀ p, i < 36 → Free B W (place t i) → p = place t i :=
    fun _ u v => False.elim (h ⟨u,v⟩)
  by_cases k : ∃ q, Free B W q ∧ tile q = t
  · obtain ⟨p,hp,tp⟩ := k
    exact ⟨p,hp,skip p,fun _ => tp⟩
  · obtain ⟨p,hp⟩ := exists_free B W
    exact ⟨p,hp,skip p,fun a => False.elim (k a)⟩

theorem miss_tail {p L t e} (a : Miss (p::L) t e) : Miss L t e :=
  fun _ h => a _ (List.mem_cons_of_mem _ h)

theorem elsewhere {B W t g x y} (c : Covers B W t g) (n : tile x ≠ t) :
    Covers (x::B) (y::W) t g := by
  intro e he empty
  obtain ⟨d,hd,s,m⟩ := c _ he (miss_tail empty)
  refine ⟨d,hd,s,fun p hp tp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · exact False.elim (n tp)
  · exact m p hp tp

/-- The key simulation step. If the abstract reply would delete an edge
which still matters, its physical cell is necessarily available. -/
theorem here {B W g x y i}
    (c : Covers B W (tile x) g) (real : Realizes (x::B) W (tile x) i y) :
    Covers (x::B) (y::W) (tile x) (turn g (cell x) i) := by
  intro e he empty
  obtain ⟨d,hd,s,m⟩ := c _ he (miss_tail empty)
  have m' : Miss (x::B) (tile x) (cut (cell x) d) := by
    intro p hp tp hc
    obtain ⟨hc,n⟩ := has_cut.mp hc
    rcases List.mem_cons.mp hp with rfl|hp
    · exact n rfl
    · exact m p hp tp hc
  have s' : Sub (cut (cell x) d) e := fun j hj => s j (has_cut.mp hj).1
  refine ⟨_,mem_W.mpr ⟨mem_B.mpr ⟨d,hd,rfl⟩,?_⟩,s',m'⟩
  intro hi
  have bound := in_tile he (s' i hi)
  let q := place (tile x) i
  have hq : tile q = tile x ∧ cell q = i := locate _ bound
  have hq' : Has (cut (cell x) d) (cell q) := hq.2.symm ▸ hi
  have no : q ∉ y::W := fun h => empty q h hq.1 (s' _ hq')
  have f : Free (x::B) W q :=
    ⟨fun h => m' q h hq.1 hq',fun h => no (List.mem_cons_of_mem _ h)⟩
  exact no (List.mem_cons.mpr (.inl (real.2.1 bound f).symm))

def LocalOK := ∀ b < 36, Safe (turn targets b (reply b))

theorem prepare {B W} (h : LocalOK) (v : Inv B W) (x : Point) :
    ∃ g i, Covers B W (tile x) g ∧ Safe (turn g (cell x) i) ∧
      (Fresh B W (tile x) → i = reply (cell x)) := by
  by_cases a : Fresh B W (tile x)
  · exact ⟨targets,_,fresh_covers a,h _ (cell_lt x),fun _ => rfl⟩
  · obtain ⟨g,s,c⟩ := v.guards (tile x)
    obtain ⟨i,_,u⟩ := uniform_reply s (cell x)
    exact ⟨g,i,c,u,fun z => False.elim (a z)⟩

def Follows (B W : List Point) (x y : Point) :=
  (Fresh B W (tile x) → y = place (tile x) (reply (cell x))) ∧
  ((∃ q, Free (x::B) W q ∧ tile q = tile x) → tile y = tile x)

theorem advance {B W x} (h : LocalOK) (v : Inv B W) (black : Free B W x) :
    ∃ y, Free (x::B) W y ∧ Follows B W x y ∧ Inv (x::B) (y::W) := by
  obtain ⟨g,i,c,s,r⟩ := prepare h v x
  obtain ⟨y,u⟩ := pick (x::B) W (tile x) i
  refine ⟨y,u.1,⟨?_,u.2.2⟩,?_,?_⟩
  · intro a
    have hi := r a
    have lt : i < 36 := hi.symm ▸ (legal_reply (cell x)).2
    have eq := locate (tile x) lt
    have f := a _ eq.1
    have n : place (tile x) i ≠ x := by
      intro hx
      exact (legal_reply (cell x)).1 (hi.symm.trans (eq.2.symm.trans (congrArg cell hx)))
    exact (u.2.1 lt ⟨by simp [n,f.1],f.2⟩).trans (congrArg (place (tile x)) hi)
  · intro p hp hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact u.1.1 hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact black.2 hw
    · exact v.separate _ hp hw
  · intro t
    by_cases eq : tile x = t
    · subst t; exact ⟨_,s,here c u⟩
    · obtain ⟨g',s',c'⟩ := v.guards t
      exact ⟨g',s',elsewhere c' eq⟩

abbrev Policy := List Point → List Point → Point → Point

/-- Every legal choice by Black generates a continuation. There is no
legality assumption on White in this definition. -/
inductive Reach (f : Policy) : List Point → List Point → Prop
  | start : Reach f [] []
  | next {B W x} : Reach f B W → Free B W x → Reach f (x::B) (f B W x::W)

/-- One fixed policy, for every play length. Check Black's formation
immediately after Black moves, without waiting for White to move. -/
def Defends (f : Policy) :=
  ∀ B W, Reach f B W → ∀ x, Free B W x →
    Unwon (x::B) ∧ Free (x::B) W (f B W x) ∧ Follows B W x (f B W x)

theorem policy (h : LocalOK) :
    ∃ f : Policy, Defends f ∧ ∀ B W, Reach f B W → Inv B W := by
  classical
  have total (B W : List Point) (x : Point) :
      ∃ y, Inv B W → Free B W x →
        Free (x::B) W y ∧ Follows B W x y ∧ Inv (x::B) (y::W) := by
    by_cases a : Inv B W ∧ Free B W x
    · obtain ⟨y,t⟩ := advance h a.1 a.2
      exact ⟨y,fun _ _ => t⟩
    · exact ⟨x,fun u v => False.elim (a ⟨u,v⟩)⟩
  let f : Policy := fun B W x => (total B W x).choose
  have good : ∀ B W, Reach f B W → Inv B W := by
    intro B W r
    induction r with
    | start => exact start (tile_of_openings h)
    | next _ legal ih => exact ((total _ _ _).choose_spec ih legal).2.2
  refine ⟨f,fun B W r x hx => ?_,good⟩
  have a := (total B W x).choose_spec (good B W r) hx
  exact ⟨a.2.2.unwon,a.1,a.2.1⟩

theorem lift_to_plane (h : LocalOK) : ∃ f : Policy, Defends f := by
  obtain ⟨f,s,_⟩ := policy h
  exact ⟨f,s⟩

#print axioms lift_to_plane
end Braid
