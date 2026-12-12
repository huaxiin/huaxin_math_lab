import OrdinaryModel
namespace Ordinary

theorem five_example : regular five = true ∧ (free five).length = 5 ∧
    live five = [[0,1],[1,8,15],[0,8,16]] ∧ InOne five :=
  ⟨by native_decide, by native_decide, by native_decide, verified _ (by native_decide)⟩

theorem six_example : regular six = true ∧ (free six).length = 6 ∧
    live six = [[0,1,6],[1,9,41],[0,9,27],[6,27,41]] ∧ InOne six :=
  ⟨by native_decide, by native_decide, by native_decide, verified _ (by native_decide)⟩

theorem up_to_four : ∀ n ∈ List.range 5, ∀ k ∈ List.range (2^11),
    noFork (small k n) = true → Admits (n/2) (List.range n) (small k n) := by
  have h : (List.range 5).all testSmall = true := by native_decide
  intro n hn
  exact small_sound (List.all_eq_true.mp h n hn)

#print axioms up_to_four
#print axioms five_example
#print axioms six_example
end Ordinary

