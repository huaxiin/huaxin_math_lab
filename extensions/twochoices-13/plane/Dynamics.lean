import Circuit

noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} (T : Board X) {x y z : X} {k j : Nat}
abbrev SetOf (X : Type u) := X → Prop
def played (B : SetOf X) (x : X) : SetOf X := fun z => z=x ∨ B z
def added (W : SetOf X) (x y : X) : SetOf X := fun z => z=y ∧ y≠x ∨ W z
def blank : SetOf X := fun _ => False
def clear (k : Nat) (W : SetOf X) := ∀ x, T.L k x → ¬W x
def insideReply (k : Nat) (x y : X) := y≠x ∧ T.L k y
def legal (x y : X) := y=x ∨ T.arrow x y

/-- A test is local if at most two black stones lie outside its goal.
    No safety on other positions is needed. -/
def near (B L : SetOf X) := ∃ s : List X, s.length≤2 ∧ ∀ x, B x → x∈s ∨ L x
def early (B : SetOf X) := ∃ s : List X, s.length≤2 ∧ ∀ x, B x → x∈s
theorem early0 : early (blank : SetOf X) := ⟨[],by simp,fun _ h => False.elim h⟩
theorem early1 : early (played blank x) :=
  ⟨[x],by simp,fun _ h => List.mem_singleton.mpr (h.resolve_right id)⟩
theorem early2 : early (played (played blank x) y) := by
  refine ⟨[y,x],by simp,?_⟩
  intro z e; simp [played,blank] at e ⊢;exact e
theorem early.nearAny {B L : SetOf X} (a : early B) : near B L := by
  obtain ⟨s,b,u⟩ := a
  exact ⟨s,b,fun _ h => .inl (u _ h)⟩
theorem near.add {B L : SetOf X} (a : near B L) (h : L x) : near (played B x) L := by
  obtain ⟨s,b,u⟩ := a
  refine ⟨s,b,?_⟩
  rintro z (rfl|t)
  · exact .inr h
  exact u z t

/-- The tree of a history-sensitive strategy can be compressed to a
    predicate on reachable boards. A response equal to x means pass. -/
structure Rule (T : Board X) where
  inv : SetOf X → SetOf X → Prop
  empty : inv blank blank
  safe : ∀ B W, inv B W → ∀ k ∈ T.E, T.clear k W → near B (T.L k) → ∃ x, T.L k x ∧ ¬B x
  move : ∀ B W, inv B W → ∀ x, ¬B x → ¬W x →
    ∃ y, (T.legal x y ∧ ¬B y) ∧ inv (played B x) (added W x y)

variable {T} (r : Rule T) {B W : SetOf X}

def freeOn (k : Nat) (B : SetOf X) : SetOf X := fun x => T.L k x ∧ ¬ B x

theorem clearMore (c : T.clear k W) (n : ¬T.insideReply k x y) :
    T.clear k (added W x y) := by
  rintro i a (⟨rfl,e⟩|b)
  · exact n ⟨e,a⟩
  exact c i a b

theorem survives {B W : SetOf X} (s : r.inv B W) (e : k ∈ T.E) (c : T.clear k W)
    (localB : near B (T.L k)) :
    ∃ R, T.Ring k R ∧ ∀ x, R x → ¬B x := by
  by_cases done : ∀ x, @freeOn X T k B x → ∃ y, @freeOn X T k B y ∧ T.arrow x y
  · have a : T.Stable k (@freeOn X T k B) :=
      ⟨r.safe _ _ s k e c localB,fun _ m => m.1,done⟩
    obtain ⟨R,b,u⟩ := T.minRing a
    exact ⟨R,b,fun x v => (u _ v).2⟩
  obtain ⟨x,u⟩ := Classical.not_forall.mp done
  obtain ⟨p,q⟩ := Classical.not_imp.mp u
  obtain ⟨y,l,v⟩ := r.move _ _ s x p.2 (c x p.1)
  have no : ¬T.insideReply k x y := by
    rintro ⟨d,b⟩
    exact q ⟨y,⟨b,l.2⟩,l.1.resolve_left d⟩
  obtain ⟨R,g,f⟩ := survives v e (clearMore c no) (localB.add p.1)
  exact ⟨R,g,fun z w t => f z w (.inr t)⟩
termination_by (T.V.filter fun x => decide (¬B x)).length
decreasing_by
  have a : x∈T.V := T.inside p.1
  have w : x ∉ T.V.filter (fun i => decide (¬played B x i)) := by simp [played]
  have sub : x :: T.V.filter (fun i => decide (¬played B x i)) ⊆
      T.V.filter (fun i => decide (¬B i)) := by
    intro y j
    rcases List.mem_cons.mp j with rfl|m
    · simp [a,p.2]
    simp only [List.mem_filter,decide_eq_true_eq] at m ⊢
    exact ⟨m.1,fun t => m.2 (.inr t)⟩
  have h := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨w,T.nv.filter _⟩) sub
  rw [List.length_cons] at h
  exact h

theorem vacant (k : Nat) : T.clear k (blank : SetOf X) := fun _ _ a => a

theorem forced (few : early B) (s : r.inv (played B x) (added W x y)) (c : T.clear k W)
    (a : T.major k x) : T.insideReply k x y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨S,z,v⟩ := survives r s (T.spans (T.site a.1.1)) (clearMore c n) (few.nearAny.add (T.site a.1.1))
  exact v _ (a.2 _ z) (.inl rfl)

def start (x : X) := choose (r.move blank blank r.empty x (fun t => t) (fun t => t))
theorem begins (x : X) :
    (T.legal x (start r x) ∧ ¬blank (start r x)) ∧
    r.inv (played blank x) (added blank x (start r x)) :=
  choose_spec (r.move blank blank r.empty x (fun t => t) (fun t => t))

include r in
theorem exclusive (p : T.major k x) (q : T.major j x) : k=j := by
  have a := forced r early0 (begins r x).2 (vacant k) p
  have b := forced r early0 (begins r x).2 (vacant j) q
  exact T.linear (T.site p.1.1) a.2 (T.site q.1.1) b.2 a.1.symm

theorem strongReply (p : T.major k x) :
    T.step k x (start r x) ∧ T.core k (start r x) := by
  have b := forced r early0 (begins r x).2 (vacant k) p
  have u : T.step k x (start r x) :=
    ⟨T.site p.1.1,b.2,(begins r x).1.1.resolve_left b.1⟩
  exact ⟨u,T.contrast p.1 p.2 u⟩

include r in
theorem disjointCore (p : T.core k x) (q : T.core j x)
    (a : k∈T.E) (b : j∈T.E) : k=j := by
  by_cases e : k=j
  · exact e
  obtain ⟨S,h,_⟩ := survives r r.empty a (vacant k) early0.nearAny
  obtain ⟨R,g,_⟩ := survives r r.empty b (vacant j) early0.nearAny
  have u : T.active k x := ⟨_,h,p _ h⟩
  have v : T.active j x := ⟨_,g,q _ g⟩
  exact exclusive r ⟨⟨u,j,Ne.symm e,v⟩,p⟩ ⟨⟨v,k,e,u⟩,q⟩

#print axioms survives
#print axioms disjointCore
end Flex.Board
