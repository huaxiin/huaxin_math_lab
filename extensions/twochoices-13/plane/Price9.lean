import Cross
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b : X}
variable (r : Rule T)

def fee (_r : Rule T) (k : Nat) (x : X) : Nat :=
  if T.active k x then
    if T.alone k x then 9 else if T.major k x then 7 else if T.loan k x then 2
    else if T.thin k then 5 else 4
  else 0

theorem fSingle (s : T.alone k x) : fee r k x = 9 := by simp [fee,s,s.1]
theorem fHigh (s : T.major k x) : fee r k x = 7 := by
  have a : ¬T.alone k x := fun v => isolated v s.1
  simp [fee,s,s.1.1,a]
theorem fLow (s : T.loan k x) : fee r k x = 2 := by
  have a : ¬T.alone k x := fun v => isolated v (activeLoan s)
  have b : ¬T.major k x := fun h => (debt s).1 (exclusive r (debt s).2 h)
  simp [fee,s,s.1,a,b]
theorem fLoose (s : T.loose k x) :
    fee r k x = if T.thin k then 5 else 4 := by
  have a : ¬T.alone k x := fun v => isolated v s.1
  simp [fee,s.1.1,a,s.2 k,noMain s]
theorem cap9 (s : T.loose k x) (t : T.active j x)
    (e : k≠j) : fee r k x + fee r j x ≤ 9 := by
  rw [fLoose r s,fLoose r (renew s t)]
  by_cases b : T.thin k
  · simp [b,noContact r b s t e]
  simp only [b,ite_false]
  split <;> decide

theorem combine9 (s : T.active k x) (t : T.active j x) (e : k≠j) :
    fee r k x + fee r j x ≤ 9 := by
  rcases category s with v|v|v|v
  · exact False.elim (v.2 ⟨_,e.symm,t⟩)
  · rw [fHigh r v,fLow r (show T.loan j x from ⟨t,_,e,v⟩)]
    decide
  · obtain ⟨i,d,g⟩ := v.2
    have l := (T.labels s t g.1.1 e).resolve_left d
    subst i
    rw [fLow r v,fHigh r g]
    decide
  exact cap9 r v t e

theorem supply9 (x : X) : total T.E (fun k => fee r k x) ≤ 9 := by
  let f := fun k => fee r k x
  have zero (k) (u : ¬T.active k x) : f k=0 := by simp [f,fee,u]
  change total T.E f ≤ _
  by_cases s : ∃ k, T.active k x
  case neg =>
    rw [zeros f T.E (fun t _ => zero _ (fun e => s ⟨t,e⟩))]
    decide
  obtain ⟨k,v⟩ := s
  rw [removeNat f (T.spans (T.site v))]
  have exclude (i) (e : i∈T.E.erase k) : i≠k := by
    intro q
    subst i
    exact (T.ne.not_mem_erase) e
  by_cases b : ∃ j, j≠k ∧ T.active j x
  case neg =>
    have h : T.alone k x := ⟨v,b⟩
    rw [zeros f (T.E.erase k) (fun i e => zero _ (fun t => b ⟨i,exclude _ e,t⟩))]
    simp [f,fSingle r h]
  obtain ⟨j,n,t⟩ := b
  have u := (List.mem_erase_of_ne n).mpr (T.spans (T.site t))
  rw [removeNat f u]
  have none (i) (e : i∈(T.E.erase k).erase j) : f i=0 := by
    apply zero
    intro a
    rcases T.labels v t a n.symm with m|m
    · exact exclude i (List.mem_of_mem_erase e) m
    subst i
    exact (T.ne.erase k).not_mem_erase e
  rw [zeros f _ none,Nat.add_zero]
  exact combine9 r v t n.symm

#print axioms supply9
end Flex.Board
