import Locality
/- Projection to the critical vertices of any block.  This does not
   require a global disjointness assumption. -/
open Relay Relay.Mark
namespace Threats.Correlation
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}
variable {A : X → Prop} {g : List X} {t : Pattern X}

def projected (I : Board X → Prop) (A : X → Prop) (t : Pattern X) :=
  ∃ g, sits g A ∧ (∀ i ∈ g, owner I A i → i ∈ t.scope) ∧ ¬ can I g (hit t)

/-- Noncritical vertices may all be requested black at once. -/
theorem saturate (a : sits g A) (R : X → Prop) (u : can I g R) :
    can I g (fun i => R i ∨ ¬ owner I A i) := by
  classical
  apply Classical.byContradiction
  intro no
  let s := g.filter (fun i => decide (R i ∨ ¬ owner I A i))
  have ink (i) : i ∈ s ↔ i ∈ g ∧ (R i ∨ ¬ owner I A i) := by simp [s]
  have m : ¬ can I g (fun i => i ∈ s) := by
    rintro ⟨p,k,f⟩
    exact no ⟨p,k,fun i h => ⟨(f i h).1,fun z => (f i h).2 ((ink i).mpr ⟨h,z⟩)⟩⟩
  obtain ⟨b,k,d⟩ := shrink (fun i h => ((ink i).mp h).1) m
  obtain ⟨p,hp,f⟩ := u
  apply k.miss
  refine ⟨p,hp,?_⟩
  intro i hi
  refine ⟨(f i hi).1,?_⟩
  intro w
  have own : owner I A i := ⟨g,a,b,k,w⟩
  exact (f i hi).2 (((ink i).mp (d i w)).2.resolve_right (fun h => h own))

theorem projectClosed (c : Closed bad I) (A : X → Prop) :
    ClosedUnder (projected I A) := by
  classical
  intro x s n d
  have choose : ∀ t : Pattern X, ∃ g : List X, t ∈ s →
      sits g A ∧ (∀ i ∈ g, owner I A i → i ∈ t.scope) ∧ ¬ can I g (hit t) := by
    intro t
    by_cases m : t ∈ s
    · obtain ⟨g,k⟩ := (d t m).1
      exact ⟨g,fun _ => k⟩
    exact ⟨[],fun b => False.elim (m b)⟩
  obtain ⟨G,h⟩ := Classical.skolem.mp choose
  let g := s.flatMap G
  let z := merge x s
  have up (t) (m : t ∈ s) (i) (e : i ∈ G t) : i ∈ g :=
    List.mem_flatMap.mpr ⟨t,m,e⟩
  have good : sits g A := by
    intro i r
    obtain ⟨t,m,e⟩ := List.mem_flatMap.mp r
    exact (h t m).1 i e
  refine ⟨z,⟨g,good,?_,?_⟩,fun _ e => e,fun _ e => e⟩
  · intro i r o
    obtain ⟨t,m,e⟩ := List.mem_flatMap.mp r
    exact List.mem_flatMap.mpr ⟨t,m,(h t m).2.1 i e o⟩
  intro u
  obtain ⟨p,hp,f⟩ := saturate good (hit z) u
  have fixed (t) (m : t ∈ s) (i) (e : i ∈ G t) (w : hit t i) (ne : i≠x) :
      p i = black :=
    (f i (up t m i e)).2 (.inl ⟨List.mem_flatMap.mpr ⟨t,m,w.1⟩,
      ne,.inl ⟨t,m,w⟩⟩)
  by_cases r : p x = free
  · obtain ⟨q,hq,y⟩ := c.play p hp x r
    have block (t) (m : t ∈ s) : ∃ i ∈ G t, New p q i := by
      apply Classical.byContradiction
      intro none
      apply (h t m).2.2
      refine ⟨q,hq,?_⟩
      intro i e
      by_cases w : i=x
      · subst i; simp [one,y.attack]
      have same := (y.rest i w).resolve_right (fun k => none ⟨i,e,k⟩)
      exact ⟨fun k => (f i (up t m i e)).1 (same.symm.trans k),
        fun k => same.trans (fixed t m i e k w)⟩
    obtain ⟨t,m⟩ := someMember n
    obtain ⟨i,e,v⟩ := block t m
    have bad : p i=black := by
      apply (f i (up t m i e)).2
      by_cases o : owner I A i
      · refine .inl ⟨List.mem_flatMap.mpr ⟨t,m,(h t m).2.1 i e o⟩,?_,.inr ?_⟩
        · intro eq
          subst i
          cases y.attack.symm.trans v.2
        intro a w
        obtain ⟨j,d',r'⟩ := block a w
        exact (h a w).2.1 i (y.unique j i r' v ▸ d') o
      exact .inr o
    cases bad.symm.trans v.1
  obtain ⟨t,m⟩ := someMember n
  apply (h t m).2.2
  refine ⟨p,hp,?_⟩
  intro i e
  have valid := (f i (up t m i e)).1
  refine ⟨valid,?_⟩
  intro k
  by_cases w : i=x
  · subst i
    cases a : p x with
    | free => contradiction
    | white => contradiction
    | black => rfl
  exact fixed t m i e k w

def reduction (I : Board X → Prop) (A : X → Prop)
    (L : List X → Prop) (r : List X) :=
  ∃ g, L g ∧ ∀ i, i ∈ r ↔ i ∈ g ∧ owner I A i

theorem project (c : Closed bad I) (A : X → Prop) (L : List X → Prop)
    (cover : ∀ g, L g → sits g A ∧ filled I g) :
    Defends (loss (reduction I A L)) := by
  refine certificate ?_ ?_ (projectClosed c A)
  · rintro r ⟨g,k,v⟩
    have good := cover g k
    refine ⟨g,good.1,fun i m o => (v i).mpr ⟨m,o⟩,?_⟩
    intro u
    obtain ⟨p,hp,f⟩ := saturate good.1 (hit (goal r)) u
    apply good.2 p hp
    intro i hi
    apply (f i hi).2
    by_cases h : owner I A i
    · exact .inl ⟨(v i).mpr ⟨hi,h⟩,trivial⟩
    exact .inr h
  rintro t ⟨g,_,_,no⟩
  apply Classical.byContradiction
  intro n
  exact no ⟨_,c.empty,fun i _ => ⟨by simp,fun r => False.elim (n ⟨i,r⟩)⟩⟩

#print axioms saturate
#print axioms project
end Threats.Correlation

