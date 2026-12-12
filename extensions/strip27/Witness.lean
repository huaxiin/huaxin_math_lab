import Plane

namespace StripBook
def bases : List Family :=
  input (include_str "front13.goals") ++
  input (include_str "reply13.goals") ++
  input (include_str "last13.goals") ++
  input (include_str "small.goals") ++
  input (include_str "e5b18.goals") ++
  input (include_str "two.goals") ++
  input (include_str "e4b9i0.goals") ++
  input (include_str "joints.goals") ++
  input (include_str "low.goals") ++
  input (include_str "five.goals") ++
  input (include_str "near.goals") ++
  input (include_str "bridges.goals") ++
  input (include_str "hard.goals")

def proofLines : List (List Nat) := readLines (include_str "cuts.dat")

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem certified : valid (normalize (tile 27)) bases proofLines = true := by
  native_decide

theorem number : bases.length = 489 := by native_decide

theorem finite27 (localGames : All bases) : Wins (tile 27) :=
  raw_of_normalized (sound certified localGames)

/-- This implication is conditional precisely on the finite component games.
    Their strategies are checked separately by the C++ certificate readers. -/
theorem ordinary27 (localGames : All bases) : RealDefense :=
  finish (finite27 localGames)

#print axioms certified
#print axioms ordinary27
end StripBook
