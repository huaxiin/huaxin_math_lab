import Sprint
namespace Outside.Real

/- The concrete rectangle has 11 columns and 9 rows.
   0 = vacant, 1 = Black, 2 = White.
   Position B is obtained from A by Black 1, White 0, Black 2, White 3
   in the first row of the free rectangle. -/
def board (small : Bool) : List Nat :=
  [2,1,2,2] ++ (if small then [2,1,1,2] else [0,0,0,0]) ++ [1,1,1] ++
[2,2,1,1,0,0,0,0,1,1,1,
 2,2,2,1,0,0,0,0,1,1,2,
 2,2,2,1,0,0,0,0,1,1,2,
 2,2,1,1,0,0,0,0,1,2,2,
 2,2,1,1,1,1,0,2,1,1,2,
 1,1,1,1,1,1,2,1,2,1,1,
 2,2,2,2,1,1,1,2,2,2,1,
 2,2,2,2,1,2,2,2,2,2,1]

def seven (x y stride : Nat) :=
  (List.range 7).map fun i => 11*y+x+i*stride

def windows : List (List Nat) :=
  (List.range 11).flatMap fun x => (List.range 9).flatMap fun y =>
    (if x < 5 then [seven x y 1] else []) ++
    (if y < 3 then [seven x y 11] else []) ++
    (if x < 5 && y < 3 then [seven x y 12] else []) ++
    (if x ≥ 6 && y < 3 then [seven x y 10] else [])

/-- Number the live cells from the left end of the top free row.
    The only extra live point is 22, respectively 18. -/
def label (small : Bool) (n : Nat) := 4*(n/11)+n%11-4-(if small then 4 else 0)

def emptySites (s : Bool) :=
  (List.range 99).filter fun i => (board s)[i]? == some 0

def emptyLabels (s : Bool) := (emptySites s).map (label s)

def mask (ids : List Nat) := ids.foldl (fun m i => m ||| 2^i) 0
def openMask (s : Bool) := mask (emptyLabels s)

def real (s : Bool) (blockedBy : Nat) : Goals :=
  windows.filterMap fun e =>
     if e.any (fun x => (board s)[x]? == some blockedBy) then none else
       some (mask ((e.filter (fun x => (board s)[x]? == some 0)).map (label s)))

def F : Goals := [4329472,240,983040,240,3840,61440,15,69905,33825,240,69904,541200,69888,139810,139808,4680,74880,149504,294912,4718592]
def G : Goals := [4473924]
def H : Goals := [270592,15,61440,15,240,3840,15,4369,33825,4368,8738,8738,4680,9344,18432,294912]
def A : Nat := 2^20-1+2^22
def B : Nat := 2^16-1+2^18

set_option maxHeartbeats 10000000

theorem lines : windows.length = 108 ∧
    (windows.all fun e => e.length == 7 && e.all (· < 99)) = true := by decide +kernel

theorem shape :
    (board false).length = 99 ∧ (board true).length = 99 ∧
    (board false).count 1 = 39 ∧ (board false).count 2 = 39 ∧
    (board true).count 1 = 41 ∧ (board true).count 2 = 41 ∧
    emptyLabels false = List.range 20 ++ [22] ∧
    emptyLabels true = List.range 16 ++ [18] ∧
    openMask false = A ∧ openMask true = B := by decide +kernel

theorem actualA : real false 2 = F ∧ real false 1 = G := by decide +kernel
theorem actualB : real true 2 = H ∧ real true 1 = [] := by decide +kernel

def checkFits (f : Goals) (a : Nat) := f.all fun m => m &&& a == m
theorem fits {f : Goals} {a : Nat} (p : checkFits f a = true) : Fits f a :=
  fun _ v => sub_and (beq_iff_eq.mp (List.all_eq_true.mp p _ v))

theorem fitF : Fits F A := fits (by decide +kernel)
theorem fitG : Fits G A := fits (by decide +kernel)
theorem fitH : Fits H B := fits (by decide +kernel)

-- No completed line is present, so the indicated legal stone counts
-- can be reached by alternating in any order within each colour.
theorem live : 0 ∉ F ∧ 0 ∉ G ∧ 0 ∉ H := by decide +kernel

end Outside.Real

