import Pairs
open Relay
namespace Threats.Intervals
open Correlation
universe u
variable {X : Type u} {L : List X → Prop}
variable {I : Board X → Prop} {B : (X → Prop) → Prop}

/-- A finite collection of ordered portions of a linear family.
    The ambient board and the family themselves may be infinite. -/
structure OrderedSystem (B : (X → Prop) → Prop) (L : List X → Prop) where
  blocks : List (X → Prop)
  order : (X → Prop) → List X
  distinct : blocks.Nodup
  valid : ∀ A ∈ blocks, B A ∧ (order A).Nodup ∧ sits (order A) A
  inside : ∀ g, L g → ∃ A ∈ blocks, g <:+: order A

/-- Different carriers have disjoint sets of critical cells. -/
def independent (I : Board X → Prop) (B : (X → Prop) → Prop) :=
  ∀ {A T}, B A → B T → A≠T → ∀ i, owner I A i → owner I T i → False

theorem assemble (R : (X → Prop) → X → Prop)
    (s : ∀ {A T}, B A → B T → A≠T → ∀ i, R A i → R T i → False)
    (single : ∀ A, B A → ∀ l : List X, l.Nodup → sits l A →
      ∃ p, Packing l p ∧ (∀ i ∈ cells p, R A i) ∧
      ∀ g, (L g ∧ g <:+: l) → covers p g)
    (f : (X → Prop) → List X) (ks : List (X → Prop)) (n : ks.Nodup)
    (good : ∀ A ∈ ks, B A ∧ (f A).Nodup ∧ sits (f A) A) :
    ∃ p : Pairs X, (cells p).Nodup ∧
      (∀ i ∈ cells p, ∃ A ∈ ks, R A i) ∧
      ∀ A ∈ ks, ∀ g, L g → g <:+: f A → covers p g := by
  induction ks with
  | nil => exact ⟨[],by simp [cells]⟩
  | cons A ks ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp n
    obtain ⟨a,v,u⟩ := good A List.mem_cons_self
    obtain ⟨q,w,k,r⟩ := ih nd (fun T m => good T (List.mem_cons_of_mem A m))
    obtain ⟨p,h,o,b⟩ := single A a _ v u
    refine ⟨p++q,?_,?_,?_⟩
    · rw [show cells (p++q) = cells p ++ cells q from List.flatMap_append]
      refine List.nodup_append.mpr ⟨h.disjoint,w,?_⟩
      intro i hi j hj e
      subst j
      obtain ⟨T,t,d⟩ := k i hj
      have ne : A≠T := fun e => na (e.symm ▸ t)
      exact s a (good T (List.mem_cons_of_mem _ t)).1 ne i (o i hi) d
    · intro i hi
      rw [show cells (p++q) = cells p ++ cells q from List.flatMap_append] at hi
      rcases List.mem_append.mp hi with y|y
      · exact ⟨A,List.mem_cons_self,o i y⟩
      obtain ⟨T,t,d⟩ := k i y
      exact ⟨T,List.mem_cons_of_mem _ t,d⟩
    intro T j g gl e
    rcases List.mem_cons.mp j with rfl|t
    · obtain ⟨x,m,d⟩ := b g ⟨gl,e⟩
      exact ⟨x,List.mem_append_left _ m,d⟩
    obtain ⟨x,m,d⟩ := r T t g gl e
    exact ⟨x,List.mem_append_right _ m,d⟩

theorem gather (c : Closed (loss L) I) (s : independent I B)
    (f : (X → Prop) → List X) (ks : List (X → Prop)) (n : ks.Nodup)
    (good : ∀ A ∈ ks, B A ∧ (f A).Nodup ∧ sits (f A) A) :
    ∃ p : Pairs X, (cells p).Nodup ∧
      (∀ i ∈ cells p, ∃ A ∈ ks, owner I A i) ∧
      ∀ A ∈ ks, ∀ g, L g → g <:+: f A → covers p g := by
  apply assemble (owner I) s _ f ks n good
  intro A _ l v u
  refine ownedPacking c A v u ?_
  intro g t
  exact ⟨t.2,fun p hp b => c.safe p hp ⟨g,t.1,b⟩⟩

/-- For targets which are intervals on a finite family of ordered
    portions, an invariant completely detectable by single-line
    observations exists exactly when a fixed pairing exists. -/
theorem separationIffPaving (lin : linearFamily B) (z : OrderedSystem B L) :
    (∃ I, Closed (loss L) I ∧ separates I B) ↔ paved L := by
  constructor
  · rintro ⟨I,c,s⟩
    obtain ⟨p,n,_,u⟩ := gather c (ownersDisjoint c lin s) z.order z.blocks z.distinct z.valid
    refine ⟨p,n,?_⟩
    intro g k
    obtain ⟨A,m,h⟩ := z.inside g k
    exact u A m g k h
  intro d
  apply pavingSuffices d
  intro g k
  obtain ⟨A,m,h⟩ := z.inside g k
  exact ⟨A,(z.valid A m).1,fun i r => (z.valid A m).2.2 i (h.subset r)⟩

theorem intervalIff {l : List X} (n : l.Nodup) (w : ∀ g, L g → g <:+: l) :
    Defends (loss L) ↔ paved L := by
  constructor
  · intro d
    obtain ⟨p,v,h⟩ := intervalPacking n w d
    exact ⟨p,v.disjoint,h⟩
  intro d
  obtain ⟨I,c,_⟩ := pavingSuffices (B := fun _ => True) d
    (fun _ _ => ⟨fun _ => True,trivial,fun _ _ => trivial⟩)
  exact ⟨I,c⟩

#print axioms separationIffPaving
#print axioms intervalIff
end Threats.Intervals

