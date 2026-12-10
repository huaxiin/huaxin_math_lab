import Init

/- Finite geometry for the three-column bound and its equality example.
   Lean 4.34.0-rc2; no external libraries. Cell (x,y) = 4*y + x.
   A Nat mask denotes a finite set. -/
namespace SharpThree

def bit (j : Nat) := 2 ^ j
def mask (cells : List Nat) : Nat := cells.foldl (fun m v => m ||| bit v) 0
def line (n start step : Nat) := mask ((List.range n).map (fun i => start + step*i))
def disjoint (a b : Nat) : Bool := (a &&& b) == 0
def subset (a b : Nat) : Bool := (a &&& b) == a
def inRows (x : Nat) (rows : List Nat) := mask (rows.map (fun y => 4*y+x))
def transverse (h : Nat) : List Nat :=
  (List.range h).map (fun y => line 4 (4*y) 1) ++
  (List.range (h-3)).flatMap (fun y => [line 4 (4*y) 5, line 4 (4*y+3) 3])
def vertical (x y : Nat) := line 7 (4*y+x) 4
def targets (h : Nat) : List Nat :=
  transverse h ++ (List.range 4).flatMap
    (fun x => (List.range (h-6)).map (vertical x))
def pairwiseLinear : List Nat → Bool
  | [] => true
  | e :: es => es.all (fun f =>
      let s := e &&& f
      (s &&& (s-1)) == 0) && pairwiseLinear es
def population (n m : Nat) := ((List.range n).filter (fun j => !(disjoint (bit j) m))).length

def board8 := bit 32 - 1
def pack8 : Bool :=
  let g := transverse 8
  g.length == 18 && decide g.Nodup && g.all (fun e =>
    subset e board8 && population 32 e == 4) &&
    pairwiseLinear g && decide (2*g.length > 32)

-- Rows 0..15 are ...W or BBBW. The four final rows are WWWW, WWWW, WWWW, WW..
def holeRows : List Nat := [2,4,7,8,11,13]
def blackCell (v : Nat) : Bool :=
  let x := v%4
  let y := v/4
  y < 16 && x < 3 && !holeRows.contains y
def whiteCell (v : Nat) : Bool :=
  let x := v%4
  let y := v/4
  if y < 16 then x == 3 else y < 19 || x < 2

def board := bit 80 - 1
def black := mask ((List.range 80).filter blackCell)
def white := mask ((List.range 80).filter whiteCell)
def free := board ^^^ (black ||| white)
def live := (targets 20).filter (fun g => disjoint g white)
def residue (g : Nat) := g &&& free

def positionCheck : Bool :=
  let all := targets 20
  let expected := (List.range 3).flatMap (fun x => (List.range 10).map (vertical x))
  all.length == 110 && decide all.Nodup &&
  disjoint black white && population 80 black == 30 && population 80 white == 30 &&
  live == expected && all.all (fun g => !(subset g black))

def minimalResidue (r : Nat) : Bool :=
  live.all (fun g => !subset (residue g) r || residue g == r)

def columnCheck (x : Nat) : Bool :=
  let lo := inRows x [2,4]
  let hi := inRows x [11,13]
  let bridge := inRows x [7,8]
  let a := residue (vertical x 4)  -- centre = 7, below cut 7/8
  let b := residue (vertical x 5)  -- centre = 8, above cut
  let exceptForced := board ^^^ (lo ||| hi)
  let lowerPorts := ((List.range 5).map (fun j => residue (vertical x j))).foldl (· ||| ·) 0
  let upperPorts := ((List.range 5).map (fun j => residue (vertical x (5+j)))).foldl (· ||| ·) 0
  residue (vertical x 0) == lo && residue (vertical x 9) == hi &&
  population 80 lo == 2 && population 80 hi == 2 && population 80 bridge == 2 &&
  a == inRows x [4,7,8] && b == inRows x [7,8,11] &&
  !subset a b && !subset b a && minimalResidue a && minimalResidue b &&
  (a &&& exceptForced) == bridge && (b &&& exceptForced) == bridge &&
  (lowerPorts &&& upperPorts) == bridge

def pairs := (List.range 3).flatMap (fun x =>
  [inRows x [2,4],inRows x [7,8],inRows x [11,13]])
def pairwiseDisjoint : List Nat → Bool
  | [] => true
  | e :: es => es.all (disjoint e) && pairwiseDisjoint es
def coverCheck : Bool :=
  pairs.length == 9 && pairs.all (fun p => subset p free && population 80 p == 2) &&
  pairwiseDisjoint pairs && live.all (fun g => pairs.any (fun p => subset p g))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem eightRows : pack8 = true := by decide +kernel
theorem legalPosition : positionCheck = true := by decide +kernel
theorem threeColumns : (List.range 3).all columnCheck = true := by decide +kernel
theorem protectivePairs : coverCheck = true := by decide +kernel
#print axioms eightRows
#print axioms legalPosition
#print axioms threeColumns
#print axioms protectivePairs

end SharpThree
