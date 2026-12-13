import Equivalence
open Relay
namespace Threats.Intervals
open Correlation
universe u
variable {X : Type u} {L : List X → Prop} {B : (X → Prop) → Prop}

def admitted (L : List X → Prop) (gs : List (List X)) := ∀ g ∈ gs, L g

def test (p : Pairs X) (gs : List (List X)) :=
  (cells p).Nodup ∧ ∀ g ∈ gs, covers p g

def live (L : List X → Prop) (s : Pairs X) :=
  ∀ gs, admitted L gs → ∃ p, s ⊆ p ∧ test p gs

def attempts (g : List X) : Pairs X := g.flatMap (fun x => g.map (fun y => (x,y)))

theorem attempt {g : List X} {e : X × X} :
    e ∈ attempts g ↔ e.1 ∈ g ∧ e.2 ∈ g := by
  obtain ⟨x,y⟩ := e
  constructor
  · intro h
    obtain ⟨i,w,q⟩ := List.mem_flatMap.mp h
    obtain ⟨j,v,u⟩ := List.mem_map.mp q
    simp only [Prod.mk.injEq] at u
    obtain ⟨rfl,rfl⟩ := u
    exact ⟨w,v⟩
  intro h
  exact List.mem_flatMap.mpr ⟨x,h.1,List.mem_map.mpr ⟨y,h.2,rfl⟩⟩

/-- Finitely many failed choices have a single finite obstruction. -/
theorem collect (s es : Pairs X) (n : ∀ e ∈ es, ¬ live L (e::s)) :
    ∃ gs, admitted L gs ∧ ∀ p, s ⊆ p → test p gs → ∀ e ∈ es, e ∉ p := by
  induction es with
  | nil => exact ⟨[],by simp [admitted]⟩
  | cons e es ih =>
    obtain ⟨a,u,w⟩ := ih (fun t m => n t (List.mem_cons_of_mem _ m))
    obtain ⟨b,k⟩ := Classical.not_forall.mp (n e List.mem_cons_self)
    obtain ⟨v,r⟩ := Classical.not_imp.mp k
    refine ⟨a++b,?_,?_⟩
    · intro g m
      exact (List.mem_append.mp m).elim (u g) (v g)
    intro p l t i z
    rcases List.mem_cons.mp z with q|q
    · subst i
      intro ep
      apply r
      refine ⟨p,?_,t.1,fun g m => t.2 _ (List.mem_append_right _ m)⟩
      intro f mf
      rcases List.mem_cons.mp mf with rfl|h
      · exact ep
      exact l h
    exact w p l ⟨t.1,fun g m => t.2 _ (List.mem_append_left _ m)⟩ i q

theorem next {s : Pairs X} (h : live L s) (g : List X) :
    ∃ t : Pairs X, live L t ∧ s ⊆ t ∧ (L g → covers t g) := by
  classical
  by_cases v : L g
  · have pos : ∃ e ∈ attempts g, live L (e::s) := by
      apply Classical.byContradiction
      intro none
      obtain ⟨gs,a,r⟩ := collect (L := L) s (attempts g) (fun i m k => none ⟨i,m,k⟩)
      have d : admitted L (g::gs) := by
        intro z k
        rcases List.mem_cons.mp k with rfl|w
        · exact v
        exact a _ w
      obtain ⟨p,sub,k,t⟩ := h _ d
      obtain ⟨e,w,y⟩ := t _ List.mem_cons_self
      exact r p sub ⟨k,fun _ b => t _ (List.mem_cons_of_mem _ b)⟩ e (attempt.mpr y) w
    obtain ⟨e,q,m⟩ := pos
    exact ⟨_,m,fun {_} v => List.mem_cons_of_mem _ v,fun _ => ⟨e,List.mem_cons_self,attempt.mp q⟩⟩
  exact ⟨s,h,fun {_} v => v,fun k => False.elim (v k)⟩

def enumerable (L : List X → Prop) := ∃ F : Nat → List X, ∀ g, L g → ∃ n, F n = g

theorem compactPairs (e : enumerable L) (root : live L []) : fixed L := by
  classical
  obtain ⟨F,all⟩ := e
  let State := {s : Pairs X // live L s}
  have one (i : Nat) (s : State) : ∃ t : State, s.val ⊆ t.val ∧ (L (F i) → covers t.val (F i)) := by
    obtain ⟨t,h,m,k⟩ := next s.property (F i)
    exact ⟨⟨t,h⟩,m,k⟩
  let seq := Nat.rec (motive := fun _ => State) ⟨[],root⟩
    (fun i s => Classical.choose (one i s))
  have step (i : Nat) : (seq i).val ⊆ (seq (i+1)).val ∧
      (L (F i) → covers (seq (i+1)).val (F i)) :=
    Classical.choose_spec (one i (seq i))
  have up (i j : Nat) (h : i≤j) : (seq i).val ⊆ (seq j).val := by
    induction h with
    | refl => exact fun {_} e => e
    | step _ ih => exact fun {_} e => (step _).1 (ih e)
  let P := fun x y => ∃ i, joined (seq i).val x y
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · rintro x y ⟨i,t⟩
    exact ⟨i,t.symm⟩
  · rintro x y z ⟨i,m⟩ ⟨j,n⟩
    obtain ⟨p,r,w,_⟩ := (seq (max i j)).property [] (by simp [admitted])
    have u := up i _ (Nat.le_max_left i j)
    have v := up j _ (Nat.le_max_right i j)
    exact oneMate w (m.imp (fun h => r (u h)) (fun h => r (u h)))
      (n.imp (fun h => r (v h)) (fun h => r (v h)))
  intro g k
  obtain ⟨i,rfl⟩ := all g k
  obtain ⟨⟨x,y⟩,m,v⟩ := (step i).2 k
  exact ⟨x,y,⟨i+1,.inl m⟩,v⟩

def locallyOrdered (B : (X → Prop) → Prop) (L : List X → Prop) :=
  ∀ gs, admitted L gs → Nonempty (OrderedSystem B (fun g => g ∈ gs))

theorem byOwners (e : enumerable L) (z : locallyOrdered B L) {I : Board X → Prop}
    (c : Closed (loss L) I) (s : independent I B) : fixed L := by
  apply compactPairs e
  intro gs t
  obtain ⟨h⟩ := z gs t
  obtain ⟨p,n,_,v⟩ := gather c s h.order h.blocks h.distinct h.valid
  refine ⟨p,by simp,n,?_⟩
  intro g k
  obtain ⟨A,m,r⟩ := h.inside g k
  exact v A m g (t g k) r

theorem countableEquivalence (lin : linearFamily B) (e : enumerable L) (z : locallyOrdered B L) :
    (∃ I, Closed (loss L) I ∧ separates I B) ↔ fixed L := by
  constructor
  · rintro ⟨I,c,s⟩
    exact byOwners e z c (ownersDisjoint c lin s)
  intro h
  apply pairingSuffices h
  intro g t
  obtain ⟨y⟩ := z [g] (by simpa [admitted] using t)
  obtain ⟨A,v,r⟩ := y.inside g List.mem_cons_self
  exact ⟨A,(y.valid _ v).1,fun i q => (y.valid _ v).2.2 i (r.subset q)⟩

#print axioms compactPairs
#print axioms countableEquivalence
end Threats.Intervals

