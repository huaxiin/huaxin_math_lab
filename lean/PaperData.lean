import Upper11

namespace SevenPaper
open SevenUpper

/-- Printed 3-round position and the nineteen unordered pairs in the paper. -/
def examplePairs : List (Fin 44 × Fin 44) :=
  [(2,3),(5,7),(9,11),(13,14),(28,31),(32,35),(37,38),(41,42),
    (10,15),(6,12),(4,19),(17,20),(22,27),(21,24),(29,39),(30,36),
    (33,43),(34,40),(18,26)]

def exampleMate (p : Fin 44) : Fin 44 :=
  (examplePairs.findSome? fun (a,b) =>
    if p = a then some b else if p = b then some a else none).getD p

set_option maxRecDepth 10000 in
theorem example_pairing : PairCover 11 (mask [0,8,1]) (mask [16,23,25]) := by
  apply checkPairs_sound (f := exampleMate)
  decide +kernel

theorem local_target_count : (goals 11).length = 47 := by decide

theorem example_live_counts :
    let alive := fun (e : Nat) => mask [16,23,25] &&& e == 0
    ((goals 11).take 11 |>.filter alive |>.length,
     (goals 11).drop 11 |>.take 16 |>.filter alive |>.length,
     (goals 11).drop 27 |>.filter alive |>.length) = (8,10,5) := by decide

def rootReps : List Nat := [0,1,4,5,8,9,12,13,16,17,20,21]

structure TreeCounts where
  nodes : Nat := 0
  leaves : Nat := 0
  three : Nat := 0
  four : Nat := 0
  five : Nat := 0
deriving BEq, DecidableEq

def TreeCounts.combine (a b : TreeCounts) : TreeCounts :=
  ⟨a.nodes+b.nodes, a.leaves+b.leaves, a.three+b.three, a.four+b.four, a.five+b.five⟩

/-- Scan the representative branches only. The 1-based round index runs from
    1 at a root (one local move and reply) to 5 at the latest leaves. -/
def tally (d : ByteArray) (s : Nat) : Nat → Nat → Nat → Nat → TreeCounts
  | 0, _, _, _ => {}
  | k+1, m, b, a =>
    if read d a == 0 then
      ⟨1,1, if k == 2 then 1 else 0, if k == 1 then 1 else 0, if k == 0 then 1 else 0⟩
    else
      (List.range 44).foldl (fun total p =>
        if free m b p then
          let i := a + 1 + 6*reflect 11 s p
          let q := reflect 11 s (read d i)
          total.combine (tally d s k (addStone m p) (addStone b q) (ptr d (i+1)))
        else total) {nodes := 1}

def rootData (t : String) : List Nat × TreeCounts :=
  let d := t.toUTF8
  (rootReps.map (fun p => read d (7*p+1)), rootReps.foldl (fun total p =>
     total.combine (tally d (read d (7*p)) 5 (addStone 0 p)
       (addStone 0 (read d (7*p+1))) (ptr d (7*p+2)))) {})

theorem printed_representatives : rootData cert11 =
    ([16,16,19,16,18,19,16,16,20,21,16,20],⟨501492,488161,10422,366967,110772⟩) := by
  native_decide

#print axioms example_pairing
#print axioms printed_representatives
end SevenPaper
