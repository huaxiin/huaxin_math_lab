import OuterModel
namespace OuterSupport

theorem lower7 : ¬ Force 7 0 0 := lower_sound 7 0 0 1 (by native_decide)
theorem upper8 : Force 8 0 0 := upper_sound 8 0 0 1 (by native_decide)
theorem exact : ∀ k, Force k 0 0 ↔ 8 ≤ k := by
  intro k
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact lower7 (mono (by omega) h)
  · intro h
    exact mono h upper8

theorem preparations : Prepare [0,1,2] 3 5 0 0 ∧
    Prepare [1,2,3] 0 5 0 0 ∧ Prepare [0,1,3] 2 5 0 0 := by
  have h : checkAll = true := by native_decide
  simp only [checkAll,Bool.and_eq_true] at h
  exact ⟨prep_sound _ _ _ _ _ _ h.1.1, prep_sound _ _ _ _ _ _ h.1.2,
    prep_sound _ _ _ _ _ _ h.2⟩

theorem inner_preparations : Prepare [4,5,6] 7 5 0 0 ∧ Prepare [5,6,7] 16 5 0 0 := by
  have h : checkInner = true := by native_decide
  rw [checkInner,Bool.and_eq_true] at h
  exact ⟨prep_sound _ _ _ _ _ _ h.1,prep_sound _ _ _ _ _ _ h.2⟩
#print axioms inner_preparations
theorem joint_switch : Sustain 9 0 0 0 := replay_sound 9 0 0 0 rootIndex (by native_decide)
#print axioms joint_switch
#print axioms exact
#print axioms preparations
end OuterSupport

