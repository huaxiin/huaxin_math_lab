import Patterns
open Relay Relay.Mark
namespace Threats
universe u
variable {X : Type u}

def goal (g : List X) : Pattern X := ⟨g,fun _ => True⟩
def loss (L : List X → Prop) (p : Board X) := ∃ g, L g ∧ ∀ i ∈ g, p i = black

/-- At depth zero only a target already filled by black is a loss. -/
def family (L : List X → Prop) : Nat → Pattern X → Prop
  | 0,t => ∃ g, L g ∧ t = goal g
  | n+1,t => family L n t ∨
      ∃ x s, s ≠ [] ∧ common (family L n) x s ∧ t = merge x s

def generated (L : List X → Prop) (t : Pattern X) := ∃ n, family L n t

/-- At most n black moves, counting a move that fills a target as a win.
    White passes are allowed here. -/
def survives (L : List X → Prop) : Nat → Board X → Prop
  | 0,p => ¬ loss L p
  | n+1,p => survives L n p ∧
       ∀ x, p x = free → ∃ q, survives L n q ∧ Turn p x q

variable {L : List X → Prop}
theorem initial {p : Board X} : Avoid (family L 0) p ↔ ¬ loss L p := by
  constructor
  · rintro h ⟨g,k,f⟩
    apply h (goal g) ⟨g,k,rfl⟩
    intro i hi
    exact ⟨by simp [f i hi],fun _ => f i hi⟩
  rintro h t ⟨g,k,rfl⟩ f
  exact h ⟨g,k,fun i hi => (f i hi).2 trivial⟩

theorem blackChild {p : Board X} {x : X} {s : List (Pattern X)}
    (z : p x=black) (a : Holds (merge x s) p) {t : Pattern X} (ht : t ∈ s) :
    Holds t p := by
  intro i hi
  have q := a i (List.mem_flatMap.mpr ⟨t,ht,hi⟩)
  refine ⟨q.1,?_⟩
  intro k
  by_cases e : i=x
  · exact e.symm ▸ z
  exact q.2 ⟨e,.inl ⟨t,ht,hi,k⟩⟩

theorem depthExact (n : Nat) (p : Board X) : Avoid (family L n) p ↔ survives L n p := by
  induction n generalizing p with
  | zero => exact initial
  | succ n ih =>
    constructor
    · intro z
      have h : Avoid (family L n) p := fun t ht => z t (.inl ht)
      refine ⟨(ih p).mp h,?_⟩
      intro x hx
      have a : ∃ q, Avoid (family L n) q ∧ Turn p x q := by
        apply Classical.byContradiction
        intro none
        obtain ⟨s,b,c,r⟩ := failure h hx none
        exact z _ (.inr ⟨x,s,b,c,rfl⟩) r
      obtain ⟨q,b,c⟩ := a
      exact ⟨q,(ih q).mp b,c⟩
    intro b t ht f
    have g : Avoid (family L n) p := (ih p).mpr b.1
    rcases ht with a|⟨x,s,k,c,rfl⟩
    · exact g t a f
    obtain ⟨t,mem⟩ := someMember k
    cases h : p x with
    | free =>
      obtain ⟨q,r,v⟩ := b.2 x h
      obtain ⟨e,m,u⟩ := crosses v k f
      exact (ih q).mpr r e (c e m).1 u
    | white => exact (f x (List.mem_flatMap.mpr ⟨t,mem,(c _ mem).2.1⟩)).1 h
    | black => exact g t (c _ mem).1 (blackChild h f mem)

theorem raise {k n : Nat} (le : k ≤ n) {t : Pattern X} (h : family L k t) :
    family L n t := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem uniform (s : List (Pattern X)) (c : ∀ t ∈ s, generated L t) :
    ∃ n, ∀ t ∈ s, family L n t := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons t s ih =>
    obtain ⟨i,a⟩ := c t List.mem_cons_self
    obtain ⟨j,b⟩ := ih (fun v k => c v (List.mem_cons_of_mem _ k))
    refine ⟨max i j,?_⟩
    intro e h
    rcases List.mem_cons.mp h with rfl|m
    · exact raise (Nat.le_max_left _ _) a
    exact raise (Nat.le_max_right _ _) (b e m)

theorem allClosed : ClosedUnder (generated L) := by
  intro x s k c
  obtain ⟨n,b⟩ := uniform s (fun t m => (c t m).1)
  exact ⟨merge x s,⟨n+1,.inr ⟨x,s,k,fun t m => ⟨b t m,(c t m).2⟩,rfl⟩⟩,
    fun _ i => i,fun _ i => i⟩

def occupied (t : Pattern X) := ∃ x, hit t x
theorem atStart {D : Pattern X → Prop} :
    Avoid D (fun _ => free) ↔ ∀ t, D t → occupied t := by
  constructor
  · intro a t ht
    apply Classical.byContradiction
    intro k
    apply a t ht
    exact fun i hi => ⟨by simp,fun v => False.elim (k ⟨i,hi,v⟩)⟩
  intro a t ht f
  obtain ⟨i,k,v⟩ := a t ht
  cases (f i k).2 v

theorem turns {p : Board X} {I : Board X → Prop}
    (h : Closed (loss L) I) (m : I p) (n : Nat) : survives L n p := by
  induction n generalizing p with
  | zero => exact h.safe p m
  | succ n ih =>
    refine ⟨ih m,?_⟩
    intro x hx
    obtain ⟨q,a,t⟩ := h.play p m x hx
    exact ⟨q,ih a,t⟩

theorem exactCriterion :
    Defends (loss L) ↔ ∀ t, generated L t → occupied t := by
  constructor
  · rintro ⟨I,h⟩ t ⟨n,v⟩
    exact atStart.mp ((depthExact n _).mpr (turns h h.empty n)) t v
  intro h
  refine ⟨Avoid (generated L),atStart.mpr h,?_,sufficesClose allClosed⟩
  intro p s
  exact initial.mp (fun t ht => s t ⟨0,ht⟩)

theorem certificate {D : Pattern X → Prop} (v : ∀ g, L g → D (goal g))
    (nonempty : ∀ t, D t → occupied t) (closed : ClosedUnder D) :
    Defends (loss L) := by
  refine ⟨Avoid D,atStart.mpr nonempty,?_,sufficesClose closed⟩
  intro p s
  apply initial.mp
  rintro t ⟨g,hg,rfl⟩
  exact s _ (v _ hg)

theorem certificateIff :
    Defends (loss L) ↔ ∃ D, (∀ g, L g → D (goal g)) ∧
      (∀ t, D t → occupied t) ∧ ClosedUnder D := by
  constructor
  · exact fun h => ⟨generated L,fun g hg => ⟨0,g,hg,rfl⟩,
      exactCriterion.mp h,allClosed⟩
  rintro ⟨D,a,b,c⟩
  exact certificate a b c

#print axioms depthExact
#print axioms exactCriterion
#print axioms certificateIff
end Threats

