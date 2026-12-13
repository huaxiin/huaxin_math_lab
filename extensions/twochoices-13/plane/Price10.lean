import Seven
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b : X}
variable (r : Rule T)

def bill8 (_r : Rule T) (k : Nat) (x : X) : Nat :=
  if T.active k x then
    if T.alone k x then 10 else if T.major k x then 8 else if T.loan k x then 2
    else if T.thin k then 6 else if T.sharedThin k x then 4 else 5
  else 0

theorem bSingle (s : T.alone k x) : bill8 r k x = 10 := by simp [bill8,s,s.1]
theorem bHigh (s : T.major k x) : bill8 r k x = 8 := by
  have a : ¬T.alone k x := fun v => isolated v s.1
  simp [bill8,s,s.1.1,a]
theorem bLow (s : T.loan k x) : bill8 r k x = 2 := by
  have a : ¬T.alone k x := fun v => isolated v (activeLoan s)
  have b : ¬T.major k x := fun h => (debt s).1 (exclusive r (debt s).2 h)
  simp [bill8,s,s.1,a,b]
theorem bLoose (s : T.loose k x) :
    bill8 r k x = if T.thin k then 6 else if T.sharedThin k x then 4 else 5 := by
  have a : ¬T.alone k x := fun v => isolated v s.1
  simp [bill8,s.1.1,a,s.2 k,noMain s]
theorem cap10 (g : T.fourDirections) (s : T.loose k x) (t : T.active j x)
    (e : k≠j) : bill8 r k x + bill8 r j x ≤ 10 := by
  have v := renew s t
  rw [bLoose r s,bLoose r v]
  by_cases b : T.thin k
  · obtain ⟨y,a,c,h⟩ := orient b s
    have n : ¬T.thin j := fun d => h.side.unshared r g ⟨_,e.symm,t,d⟩
    have f : T.sharedThin j x := ⟨_,e,s.1.1,b⟩
    simp [b,n,f]
  by_cases d : T.thin j
  · have f : T.sharedThin k x := ⟨_,e.symm,t,d⟩
    simp [b,d,f]
  simp only [b,d,ite_false]
  split <;> split <;> decide

theorem combine10 (g : T.fourDirections) (s : T.active k x) (t : T.active j x) (e : k≠j) :
    bill8 r k x + bill8 r j x ≤ 10 := by
  rcases category s with v|v|v|v
  · exact False.elim (v.2 ⟨_,e.symm,t⟩)
  · rw [bHigh r v,bLow r (show T.loan j x from ⟨t,_,e,v⟩)]
    decide
  · obtain ⟨i,d,g⟩ := v.2
    have l := (T.labels s t g.1.1 e).resolve_left d
    subst i
    rw [bLow r v,bHigh r g]
    decide
  exact cap10 r g v t e

theorem supply10 (g : T.fourDirections) (x : X) : total T.E (fun k => bill8 r k x) ≤ 10 := by
  let f := fun k => bill8 r k x
  have zero (k) (u : ¬T.active k x) : f k=0 := by simp [f,bill8,u]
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
    simp [f,bSingle r h]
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
  exact combine10 r g v t n.symm

#print axioms supply10
end Flex.Board
