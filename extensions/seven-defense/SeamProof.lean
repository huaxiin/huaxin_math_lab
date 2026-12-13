import SeamModel

namespace Seam
theorem short_window : statement ring 5 := reduce _ _ (by native_decide)
theorem deny_six : statement single 6 := reduce _ _ (by native_decide)
theorem two_cores : statement two 6 := reduce _ _ (by native_decide)
theorem deny_seven : statement three 7 := reduce _ _ (by native_decide)
theorem endpoints :
    single.flatten.Nodup ∧ two.flatten.Nodup ∧ three.flatten.Nodup ∧
    targetFamily.length = 30 ∧ targetFamily.Nodup ∧
    (targetFamily.all (fun e => e.all (fun x => x < 48))) = true := by
  native_decide

theorem hours (u v w : Nat) :
  6*u+7*v+7*w + (u+w)/2 = 6*(u+v+w)+((u+v+w)+(v+2*w))/2 ∧
  6*u+7*v+7*w + (u+w+1)/2 = 6*(u+v+w)+((u+v+w)+(v+2*w)+1)/2 := by
  omega

#print axioms short_window
#print axioms deny_seven
#print axioms hours
end Seam

