import Upper

namespace SevenUpper
def cert10 : String := include_str "data/h10.dat"
theorem upper10 : StopsIn 10 4 0 0 := by
  apply run_sound (t := cert10)
  native_decide
#print axioms upper10
end SevenUpper
