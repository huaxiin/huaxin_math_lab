import CylinderModel

namespace CylinderSeven

theorem lower4 : ¬ Force 4 0 0 :=
  lower_sound 4 0 0 1 (by native_decide)

theorem upper5 : Force 5 0 0 :=
  upper_sound 5 0 0 28 1 (by native_decide)

theorem exact : ∀ k, Force k 0 0 ↔ 5 ≤ k := by
  intro k
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact lower4 (mono (by omega) h)
  · intro h
    exact mono h upper5

#print axioms exact
end CylinderSeven

