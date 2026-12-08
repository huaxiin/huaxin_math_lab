import Upper

namespace SevenUpper
def cert7 : String := include_str "data/h7.dat"
theorem upper7 : StopsIn 7 2 0 0 := by
  apply run_sound (t := cert7)
  native_decide
#print axioms upper7
end SevenUpper
