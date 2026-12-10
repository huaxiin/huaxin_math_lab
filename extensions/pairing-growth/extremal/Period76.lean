import Init

/- Finite certificate for the 76-row pattern. Cells are numbered 4*y+x.
   Positive or negative offsets point to mates on the actual infinite strip.
   1000 denotes White and zero is an available Black cell. -/
namespace SevenPeriod
def tags : Array Int := #[
  1000, -5, -3, 9, 15, 1, -1, 9, 15, 1, -1, 4, -9, 1, -1, -4,
  -9, 1000, 6, -15, 5, 1, -1, -15, -6, -5, 1000, 3, 1000, 0, -3, 9,
  5, 1, -1, 3, 15, -5, -3, 1000, -9, 4, 1, -1, 3, -4, 6, -3,
  1, -1, 5, -15, -6, 10, 1000, -5, 1000, 0, 6, 6, 10, 1, -1, -10,
  -6, -6, 0, 1000, 10, 1000, -10, 0, 1, -1, 6, 0, 5, 2, -10, -2,
  -6, -5, 1000, 0, 1000, 0, 6, 0, 10, 2, 3, -2, -6, -3, 0, 1000,
  10, 1000, -10, 0, 1, -1, 6, 0, 5, 2, -10, -2, -6, -5, 1000, 0,
  1000, 0, 6, 0, 10, 2, 3, -2, -6, -3, 0, 1000, 10, 1000, -10, 0,
  1, -1, 6, 0, 5, 2, -10, -2, -6, -5, 1000, 0, 1000, 0, 6, 0,
  10, 2, 3, -2, -6, -3, 0, 1000, 10, 1000, -10, 0, 1, -1, 6, 0,
  5, 2, -10, -2, -6, -5, 1000, 0, 1000, 0, 6, 0, 10, 2, 3, -2,
  -6, -3, 0, 1000, 10, 1000, -10, 0, 1, -1, 6, 0, 5, 2, -10, -2,
  -6, -5, 1000, 0, 1000, 0, 6, 0, 10, 2, 3, -2, -6, -3, 0, 1000,
  10, 1000, -10, 0, 1, -1, 6, 0, 5, 2, -10, -2, -6, -5, 1000, 0,
  1000, 0, 6, 0, 10, 2, 3, -2, -6, -3, 0, 1000, 15, 1000, -10, 3,
  15, 2, -3, -2, 10, 2, 4, -2, 1, -1, -4, -15, 1000, 3, -10, -15,
  -3, 3, 1, -1, -3, 3, 0, 1000, -3, 1000, 5, 6, 15, 1, -1, -5,
  5, -6, 1000, 9, 4, -5, 1, -1, -4, 1, -1, -15, -9, 3, 1, -1,
  -3, 3, 5, 1000, -3, 1000, 5, -5, 5, 1, -1, -5, 5, -5, 1000, 3
]

def label (v : Int) : Int := tags[(v % 304).toNat]!
def cells : List Int := (List.range 304).map Int.ofNat
def rowRepresentatives : List Int := (List.range 76).map Int.ofNat
def line (first stride : Int) (length : Nat) : List Int :=
  (List.range length).map (fun j => first + stride * Int.ofNat j)
def protectedLine (g : List Int) : Bool :=
  g.any (fun v =>
    let offset := label v
    offset == 1000 || (offset != 0 && g.contains (v + offset)))

def countsAndMates : Bool :=
  tags.size == 304 &&
  (tags.toList.filter (fun x => x == 1000)).length == 40 &&
  (tags.toList.filter (fun x => x == 0)).length == 40 &&
  cells.all (fun v =>
    let offset := label v
    offset == 1000 || offset == 0 ||
      (offset.natAbs <= 24 && label (v + offset) == -offset))

def allGoals : Bool := rowRepresentatives.all (fun y =>
  let left := 4*y
  [1, 5, -3].all (fun s => protectedLine (line left s 4)) &&
  [0, 1, 2, 3].all (fun x => protectedLine (line (left+x) 4 7)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
theorem count_and_reciprocity : countsAndMates = true := by native_decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
theorem all_532_goal_types : allGoals = true := by native_decide
#print axioms count_and_reciprocity
#print axioms all_532_goal_types
end SevenPeriod
