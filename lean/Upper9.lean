import Upper

namespace SevenUpper
def cert9 : String := include_str "data/h9.dat"
theorem upper9 : StopsIn 9 4 0 0 := by
  apply run_sound (t := cert9)
  native_decide
#print axioms upper9
end SevenUpper
