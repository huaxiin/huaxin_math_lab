import HallProbe
import Adverse

namespace SevenHallReplay
open SevenUpper SevenHall SevenAdverse

/-- Six little-endian base-90 digits immediately before the stored move
give the candidate cell set. Decoding arbitrary data is safe because
partialCover_hallOK applies to every possible candidate cell set. -/
def witnessCells (data : ByteArray) (off : Nat) : Nat :=
  ptr data (off-6) + 729000*ptr data (off-3)

def can (h : Nat) (data : ByteArray) (off m b : Nat) : Bool :=
  hallOK h m b (witnessCells data off)

def data8 := (include_str "data/hall8.txt").toUTF8
def data9 := (include_str "data/hall9.txt").toUTF8

theorem lower8 : ¬ PartialStops 8 2 0 0 :=
  replay_sound data8 (can 8 data8) (fun _ _ _ => partialCover_hallOK static8)
    2 6 0 0 (by native_decide)

theorem lower9 : ¬ PartialStops 9 3 0 0 :=
  replay_sound data9 (can 9 data9) (fun _ _ _ => partialCover_hallOK static9)
    3 6 0 0 (by native_decide)

end SevenHallReplay

