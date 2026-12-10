import Init

/- y=0 in each local cap is the seam edge. Global cell numbers are 4*y+x. -/
namespace CapGeometry

abbrev Goal := List Nat

def cell (x y : Nat) : Nat := 4*y + x

def rows (h : Nat) : List Goal :=
  (List.range h).map fun y => (List.range 4).map fun x => cell x y

def diagonals (h : Nat) : List Goal :=
  (List.range (h - 3)).flatMap fun y =>
    [(List.range 4).map (fun x => cell x (y+x)),
     (List.range 4).map (fun x => cell x (y+3-x))]

def sevens (h : Nat) : List Goal :=
  (List.range 4).flatMap fun x =>
    (List.range (h - 6)).map fun y => (List.range 7).map fun j => cell x (y+j)

def targets (h : Nat) : List Goal := rows h ++ diagonals h ++ sevens h

def endGoals : List Goal :=
  (List.range 4).map (fun x => (List.range 4).map fun y => cell x y) ++
    [[cell 2 0, cell 1 1, cell 0 2], [cell 1 0, cell 2 1, cell 3 2],
     [cell 1 0, cell 0 1]]

def cap (h : Nat) : List Goal := targets h ++ endGoals

def covers (a b : Nat) : Bool :=
  let lower := (cap a).map fun edge => edge.map fun p => cell (p%4) (a-1-p/4)
  let upper := (cap b).map fun edge => edge.map fun p => cell (p%4) (a+p/4)
  (targets (a+b)).all fun g => (lower ++ upper).any fun w => w.all fun p => g.contains p

set_option maxRecDepth 100000

theorem cover_seventeen : covers 8 9 = true := by decide +kernel
theorem cover_eighteen : covers 9 9 = true := by decide +kernel

theorem seventeen_clock : max (16+13) (18+9) = 29 := by decide
theorem eighteen_clock : max (16+18) (18+16) = 34 := by decide

end CapGeometry
