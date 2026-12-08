import Std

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

theorem cover_twelve   : covers 6 6 = true := by decide +kernel
theorem cover_thirteen : covers 6 7 = true := by decide +kernel
theorem cover_fourteen : covers 7 7 = true := by decide +kernel
theorem cover_fifteen  : covers 7 8 = true := by decide +kernel
theorem cover_sixteen  : covers 8 8 = true := by decide +kernel

/- Each unsealed side advances when charged a round. A side can be
   charged at most q rounds. At the joint deadline, both charges have
   reached the respective pairing thresholds, as long as play continues. -/
def jointDeadline (k₁ q₁ k₂ q₂ : Nat) : Nat := max (k₁ + q₂) (q₁ + k₂)

theorem charges_at_deadline {a b k₁ q₁ k₂ q₂ : Nat}
    (ha : a ≤ q₁) (hb : b ≤ q₂)
    (deadline : jointDeadline k₁ q₁ k₂ q₂ ≤ a + b) :
    k₁ ≤ a ∧ k₂ ≤ b := by
  unfold jointDeadline at deadline
  have left := Nat.le_trans (Nat.le_max_left (k₁ + q₂) (q₁ + k₂)) deadline
  have right := Nat.le_trans (Nat.le_max_right (k₁ + q₂) (q₁ + k₂)) deadline
  exact ⟨Nat.le_of_add_le_add_right (Nat.le_trans left (Nat.add_le_add_left hb a)),
         Nat.le_of_add_le_add_left (Nat.le_trans right (Nat.add_le_add_right ha b))⟩

/- Occupied cells at the end of trace22-short.json, numbered 4*y+x. -/
def moves22 : List (Nat × Nat) := [
  (58,33),(35,44),(50,53),(59,56),(39,43),(37,40),(47,32),(51,48),
  (42,34),(62,54),(57,60),(61,63),(41,46),(38,36),(12,29),(24,20),
  (3,9),(27,22),(1,2),(26,25),(15,13),(10,0)]

def fourGoals : List Goal :=
  [[16,17,18,19], [16,21,26,31], [24,21,18,15], [15,19,23,27,31,35,39]]

def holes22 : List Goal :=
  fourGoals.map (fun g => g.filter fun p => !(moves22.map Prod.fst).contains p)

theorem trace22_valid :
    let black := moves22.map Prod.fst
    let white := moves22.map Prod.snd
    moves22.length = 22 ∧ (black ++ white).Nodup ∧
    (black ++ white).all (· < 64) = true ∧
    (targets 16).all (fun g => !(g.all black.contains)) = true ∧
    fourGoals.all (fun g => (targets 16).contains g && !(g.any white.contains)) = true ∧
    holes22 = [[16,17,18,19],[16,21,31],[21,18],[19,23,31]] := by decide +kernel

/- Try every pair in each goal. It can coincide with an earlier pair, or
   have two fresh endpoints. These are exactly the choices in a matching. -/
def matchGoals (used : List (Nat × Nat)) : List Goal → Bool
  | [] => true
  | g :: rest => g.any fun x => g.any fun y =>
      x < y && used.all (fun p => (p.1 == x && p.2 == y) ||
        (p.1 != x && p.1 != y && p.2 != x && p.2 != y)) &&
      matchGoals ((x,y)::used) rest

theorem trace22_four_goals_have_no_matching : matchGoals [] holes22 = false := by decide +kernel

/- The penultimate positions of the other four fixed strategies. In each case
   the selected goals form a subset of the ordinary tile's target family. -/
def blockedMatchingExample (h rounds : Nat) (moves : List (Nat × Nat))
    (selected : List Goal) : Bool :=
  let black := moves.map Prod.fst
  let white := moves.map Prod.snd
  moves.length == rounds && decide (black ++ white).Nodup &&
  (black ++ white).all (· < 4*h) &&
  (targets h).all (fun g => !(g.all black.contains)) &&
  selected.all (fun g => (targets h).contains g && !(g.any white.contains)) &&
  !(matchGoals [] (selected.map (fun g => g.filter (fun p => !(black.contains p)))))

def sixGoals : List Goal :=
  [[4,9,14,19],[16,13,10,7],[8,9,10,11],[8,13,18,23],[20,17,14,11],[16,17,18,19]]

theorem penultimate12 : blockedMatchingExample 12 14
    [(37,33),(31,34),(43,42),(47,39),(35,30),(26,32),(28,25),(45,46),
     (24,27),(44,41),(20,14),(6,12),(19,23),(4,5)]
    [[24,21,18,15],[16,17,18,19],[16,21,26,31]] = true := by decide +kernel

theorem penultimate13 : blockedMatchingExample 13 15
    [(48,42),(49,51),(50,33),(44,38),(45,46),(36,40),(39,34),(28,30),
     (43,35),(32,29),(0,15),(20,25),(23,22),(16,12),(26,21)]
    sixGoals = true := by decide +kernel

theorem penultimate14 : blockedMatchingExample 14 16
    [(52,43),(53,55),(54,36),(48,42),(49,50),(40,34),(32,29),(28,30),
     (44,38),(41,37),(45,46),(0,15),(20,25),(23,22),(16,12),(26,21)]
    sixGoals = true := by decide +kernel

theorem penultimate15 : blockedMatchingExample 15 19
    [(56,47),(57,59),(58,40),(52,46),(53,54),(44,38),(36,33),(32,34),
     (48,42),(45,41),(49,50),(19,29),(23,27),(16,18),(26,31),(20,25),
     (22,21),(24,28),(10,7)]
    [[0,5,10,15],[4,9,14,19],[8,9,10,11],[12,13,14,15],[20,17,14,11],
     [0,4,8,12,16,20,24]] = true := by decide +kernel

theorem five_uniform_deadlines :
    [jointDeadline 5 10 5 10, jointDeadline 5 10 6 11,
     jointDeadline 6 11 6 11, jointDeadline 6 11 9 14,
     jointDeadline 9 14 9 14] = [15, 16, 17, 20, 23] := by decide +kernel

#print axioms cover_twelve
#print axioms cover_thirteen
#print axioms cover_fourteen
#print axioms cover_fifteen
#print axioms cover_sixteen
#print axioms charges_at_deadline
#print axioms five_uniform_deadlines
#print axioms trace22_valid
#print axioms trace22_four_goals_have_no_matching
#print axioms penultimate12
#print axioms penultimate13
#print axioms penultimate14
#print axioms penultimate15
end CapGeometry
