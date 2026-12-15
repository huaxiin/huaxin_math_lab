module
public import Adverse
public import Sweep
meta import Adverse
meta import Sweep
@[expose] public section
namespace Contacts

/-- The sweeps quantify over all 5^8 rows, including overshoots and rows
that do not use the four lower windows already hit by White at square 1. -/
theorem screen_pre : screen false 12 preRows = true := by native_decide
theorem screen_cap : screen true 18 capRows = true := by native_decide
theorem screen_tag : screen true 17 tagRows = true := by native_decide

theorem pre_limit {a} (pa : Profile a) (s : Safe (named a)) : score a ≤ 11 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨r,m,p⟩ := screen_sound screen_pre pa h
  exact before_attacks r m (safe_mono (join_refines (refine_refl core) p) s)

theorem adaptive_limit {a w} (pa : Profile a)
    (s : Safe (turn (named a) 4 w)) : score a ≤ 17 := by
  have := forced_one s
  subst w
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨r,m,p⟩ := screen_sound screen_cap pa h
  exact cap_attacks r m (safe_mono (weaker_forced p) s)

theorem tag_limit {a} (pa : Profile a) (s : Safe (afterTag a)) :
    score a ≤ 16 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨r,m,p⟩ := screen_sound screen_tag pa h
  apply tag_attacks r m
  unfold afterTag at s ⊢
  rw [turn_join] at s ⊢
  exact safe_mono (join_refines (weaker_forced p) (refine_refl _)) s

#print axioms pre_limit
#print axioms adaptive_limit
#print axioms tag_limit

end Contacts
