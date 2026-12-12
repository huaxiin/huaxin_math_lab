import Limit
open Relay Relay.Mark
namespace StripBook.Higher

/-- The one-ended half-strip uses precisely the union of the target
    families on its finite initial intervals. -/
def HalfEnd : Prop := Defends (fun p => ∃ n, bad (actualEnd n) p)
def CofinalEnds : Prop := ∀ k : Nat, ∃ n ≥ k, Wins (actualEnd n)

theorem nested {m n : Nat} (mn : m ≤ n) {g : List Nat} (q : g ∈ actualEnd m) :
    g ∈ actualEnd n := by
  obtain ⟨hg,u⟩ := List.mem_filter.mp q
  apply List.mem_filter.mpr
  constructor
  · simp only [endBlock,List.mem_append] at hg ⊢
    exact hg.imp (fun h => h.imp_left (subTile mn)) id
  · apply List.all_eq_true.mpr
    intro i hi
    have t : i < 4*m := of_decide_eq_true (List.all_eq_true.mp u i hi)
    exact decide_eq_true (by omega)

theorem restrictEnd {m n : Nat} (mn : m ≤ n) (a : Wins (actualEnd n)) :
    Wins (actualEnd m) := by
  obtain ⟨I,h⟩ := a
  refine ⟨I,h.empty,?_,h.play⟩
  rintro p hp ⟨g,hg,u⟩
  exact h.safe p hp ⟨g,nested mn hg,u⟩

/-- Index the finite tests by the actual cells allowed to occur in a target. -/
def confined (S : List Nat) (p : Board Nat) : Prop :=
  ∃ n, ∃ g ∈ actualEnd n, (∀ i ∈ g, i ∈ S) ∧ held g p

theorem upperBound (s : List Nat) : ∃ n : Nat, ∀ i ∈ s, i < 4*n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x t ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+x+1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e|e
    · omega
    have := hm i e
    omega

theorem diminish {g : List Nat} {m n : Nat} (e : g ∈ actualEnd n)
    (lim : ∀ i ∈ g, i < 4*m) : g ∈ actualEnd m := by
  refine List.mem_filter.mpr ⟨?_,List.all_eq_true.mpr (fun i hi => decide_eq_true (lim i hi))⟩
  have hg := (List.mem_filter.mp e).1
  simp only [endBlock,List.mem_append] at hg ⊢
  rcases hg with (f|r)|r
  · apply Or.inl
    apply Or.inl
    simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at f ⊢
    rcases f with ((⟨y,_,rfl⟩|⟨y,_,rfl⟩)|⟨y,_,rfl⟩)|⟨x,hx,y,_,rfl⟩
    · have := lim _ (List.mem_map.mpr ⟨0,by decide,rfl⟩)
      exact .inl (.inl (.inl ⟨y,by omega,rfl⟩))
    · have := lim _ (List.mem_map.mpr ⟨3,by decide,rfl⟩)
      exact .inl (.inl (.inr ⟨y,by omega,rfl⟩))
    · have := lim _ (List.mem_map.mpr ⟨0,by decide,rfl⟩)
      exact .inl (.inr ⟨y,by omega,rfl⟩)
    · have := lim _ (List.mem_map.mpr ⟨6,by decide,rfl⟩)
      exact .inr ⟨x,hx,y,by omega,rfl⟩
  · exact .inl (.inr r)
  · exact .inr r

theorem toHalfEnd (h : CofinalEnds) : HalfEnd := by
  have smallRisk (S : List Nat) : LocalCompact.supported S (confined S) := by
    rintro p q eq ⟨n,g,hg,u,b⟩
    exact ⟨n,g,hg,u,fun i hi => (eq i (u i hi)).symm.trans (b i hi)⟩
  have expand (S T : List Nat) (sub : S ⊆ T) (p : Board Nat) :
      confined S p → confined T p := by
    rintro ⟨n,g,hg,u,b⟩
    exact ⟨n,g,hg,fun i hi => sub (u i hi),b⟩
  have each (S : List Nat) : Defends (confined S) := by
    obtain ⟨m,hm⟩ := upperBound S
    obtain ⟨n,le,e⟩ := h m
    obtain ⟨I,c⟩ := restrictEnd le e
    refine ⟨I,c.empty,?_,c.play⟩
    rintro p hp ⟨k,g,hg,u,b⟩
    exact c.safe p hp ⟨g,diminish hg (fun i hi => hm i (u i hi)),b⟩
  obtain ⟨I,c⟩ := LocalCompact.combine confined expand smallRisk each
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨n,g,hg,v⟩
  exact c.safe p hp ⟨g,n,g,hg,fun _ h => h,v⟩

theorem fromHalfEnd (h : HalfEnd) (n : Nat) : Wins (actualEnd n) := by
  obtain ⟨I,c⟩ := h
  exact ⟨I,c.empty,fun p hp z => c.safe p hp ⟨n,z⟩,c.play⟩

theorem halfIff : CofinalEnds ↔ HalfEnd :=
  ⟨toHalfEnd,fun h n => ⟨n,Nat.le_refl _,fromHalfEnd h n⟩⟩

theorem halfSuffices (h : HalfEnd) : PlaneDefense :=
  planeFromEnds (halfIff.mpr h)

/-- Even an extension by an unspecified positive distance suffices if
    it is available at every defensible height above a given seed. -/
theorem extendForever {a : Nat} (seed : Wins (actualEnd a))
    (step : ∀ n ≥ a, Wins (actualEnd n) → ∃ m > n, Wins (actualEnd m)) :
    HalfEnd ∧ PlaneDefense := by
  have u : ∀ k : Nat, ∃ m ≥ a+k, Wins (actualEnd m) := by
    intro k
    induction k with
    | zero => exact ⟨a,Nat.le_refl _,seed⟩
    | succ k ih =>
      obtain ⟨n,l,t⟩ := ih
      obtain ⟨m,g,v⟩ := step n (by omega) t
      exact ⟨m,by omega,v⟩
  have c : CofinalEnds := by
    intro k
    obtain ⟨m,l,t⟩ := u k
    exact ⟨m,by omega,t⟩
  exact ⟨toHalfEnd c,planeFromEnds c⟩

#print axioms halfIff
#print axioms extendForever
end StripBook.Higher

