import Std

/- All coordinates are (column, row). The board has 28 columns and 7 rows.
   The horizontal starts in each row are 0, 7, 14, 21. Each possible vertical
   seven and each full-height diagonal seven is included. -/
namespace StripObstruction

inductive Segment where
  | horizontal (row block : Nat)
  | vertical   (column : Nat)
  | rising     (column : Nat)
  | falling    (column : Nat)

def cell : Segment → Nat → Nat × Nat
  | .horizontal row block, i => (7 * block + i, row)
  | .vertical column, i      => (column, i)
  | .rising column, i        => (column + i, i)
  | .falling column, i       => (column + i, 6 - i)

def segments : List Segment :=
  (List.range 7).flatMap (fun row => (List.range 4).map (.horizontal row)) ++
  (List.range 28).map .vertical ++
  (List.range 22).map .rising ++ (List.range 22).map .falling

def squares (s : Segment) : List (Nat × Nat) :=
  (List.range 7).map (cell s)

def linearIndex (p : Nat × Nat) : Nat := 28 * p.2 + p.1
def mask (s : Segment) : Nat :=
  (squares s).foldl (fun a p => a ||| (1 <<< linearIndex p)) 0

/-- Nonzero n loses its least significant set bit in n AND (n-1). -/
def atMostOneBit (n : Nat) : Bool := (n &&& (n - 1)) == 0

def intersectionsOk : List Nat → Bool
  | [] => true
  | m :: ms => ms.all (fun n => atMostOneBit (m &&& n)) && intersectionsOk ms

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem segment_count : segments.length = 100 := by decide

theorem legal_sevens :
    segments.all (fun s =>
      (squares s).length == 7 &&
      decide (squares s).Nodup &&
      (squares s).all (fun p => decide (p.1 < 28 ∧ p.2 < 7))) = true := by decide

theorem distinct_masks : (segments.map mask).Nodup := by decide
theorem intersections_at_most_one_bit :
    intersectionsOk (segments.map mask) = true := by decide

theorem capacity : 28 * 7 < 2 * segments.length := by decide

-- The paper deduces the global statement by pigeonhole and translation.
#print axioms StripObstruction.legal_sevens
#print axioms StripObstruction.intersections_at_most_one_bit

end StripObstruction
