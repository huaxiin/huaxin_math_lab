import SimpleDefs
namespace SevenAdverse
open SevenUpper SevenHall

def moves7 := (include_str "data/simple7.txt").toUTF8
def moves10 := (include_str "data/simple10.txt").toUTF8
theorem lower7 : ¬PartialStops 7 1 0 0 := run_sound static7 moves7 (by native_decide)
theorem lower10 : ¬PartialStops 10 3 0 0 := run_sound static10 moves10 (by native_decide)
end SevenAdverse
