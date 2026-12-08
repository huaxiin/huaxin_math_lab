import Adverse
namespace SevenAdverse
open SevenUpper SevenHall

/-- Hoist constant board lists outside the traversal. -/
def capacityFor {h : Nat} (cc : List (List Nat)) (es : List Nat) (ps : List (Pt h))
    (m b : Nat) : Bool :=
  let vacant := ps.filter fun p : Pt h => free m b p
  let hit := cc.filterMap (fun ds => ds.find? fun e => b &&& e == 0)
  decide (2*hit.length ≤ vacant.length) &&
    es.all fun e => b &&& e != 0 ||
      decide (2 ≤ (vacant.filter fun p : Pt h => e &&& cellBit p != 0).length)

def run (h k : Nat) (data : ByteArray) : Bool :=
  let req := capacityFor (classes h) (goals h) (List.finRange (4*h))
  check (4*h) (goals h) data (fun _ => req) k 0 0 0

theorem run_sound {h k : Nat} (st : Static h) (data : ByteArray)
    (ok : run h k data = true) : ¬ PartialStops h k 0 0 := by
  apply replay_sound data _ _ k 0 0 0 ok
  intro off m b cover
  exact partialCover_capacity st cover

end SevenAdverse

