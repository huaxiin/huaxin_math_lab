import PortModel
namespace Twelve

theorem lower5 : ¬ Force 5 0 0 := lower_sound 5 0 0 (by native_decide)
theorem upper6 : Force 6 0 0 := upper_sound 6 0 0 1 (by native_decide)
theorem exact : ∀ k, Force k 0 0 ↔ 6 ≤ k := by
  intro k
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact lower5 (mono (by omega) h)
  · intro h
    exact mono h upper6

theorem preparations : (∀ y ∈ List.range 4, Prepare (left3 y) (4*y+3) 5 0 0) ∧
    Prepare [1,2,3] 0 5 0 0 := by
  have h : checkAll = true := by native_decide
  rw [checkAll,Bool.and_eq_true] at h
  exact ⟨fun y hy => prep_sound _ _ _ _ _ _ (List.all_eq_true.mp h.1 y hy),
        prep_sound _ _ _ _ _ _ h.2⟩

#print axioms exact
#print axioms preparations
end Twelve

