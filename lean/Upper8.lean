import Upper

namespace SevenUpper
def cert8 : String := include_str "data/h8.dat"
theorem upper8 : StopsIn 8 3 0 0 := by
  apply run_sound (t := cert8)
  native_decide
#print axioms upper8
end SevenUpper
