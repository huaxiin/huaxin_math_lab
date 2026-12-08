import Upper

namespace SevenUpper
def cert11 : String := include_str "data/h11.dat"
theorem upper11 : StopsIn 11 5 0 0 := by
  apply run_sound (t := cert11)
  native_decide
#print axioms upper11
end SevenUpper
