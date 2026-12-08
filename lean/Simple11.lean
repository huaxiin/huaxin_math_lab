import SimpleDefs
namespace SevenAdverse
open SevenUpper SevenHall

def moves11 := (include_str "data/simple11.txt").toUTF8
theorem lower11 : ¬PartialStops 11 4 0 0 := run_sound static11 moves11 (by native_decide)
end SevenAdverse
