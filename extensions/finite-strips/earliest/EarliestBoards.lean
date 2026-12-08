import Init

/- Complete finite verification of five favorable histories and their matchings.
   If the final Black set contains no target, monotonicity implies that no black
   prefix won. All initial stones and pair endpoints combined must be distinct. -/
namespace EarliestBoards

abbrev Pair := Nat × Nat
def cell (x y : Nat) := 4*y+x

def targets (h : Nat) : List (List Nat) :=
  (List.range h).map (fun y => (List.range 4).map (fun x => cell x y)) ++
  (List.range (h-3)).flatMap (fun y =>
    [(List.range 4).map (fun x => cell x (y+x)),
     (List.range 4).map (fun x => cell x (y+3-x))]) ++
  (List.range 4).flatMap (fun x =>
    (List.range (h-6)).map (fun y => (List.range 7).map (fun j => cell x (y+j))))

def validates (h t : Nat) (black white : List Nat) (pairs : List Pair) : Bool :=
  let all := black ++ white ++ pairs.flatMap (fun p => [p.1,p.2])
  black.length == t && white.length == t && all.length == 4*h &&
  decide all.Nodup && all.all (fun v => v < 4*h) &&
  (targets h).all (fun g =>
    !(g.all black.contains) &&
    (g.any white.contains || pairs.any (fun p => g.contains p.1 && g.contains p.2)))

set_option maxRecDepth 30000

def black12 : List Nat := [0, 27, 29, 45]
def white12 : List Nat := [12, 23, 24, 30]
def pairs12 : List Pair := [(1,3), (2,10), (4,6), (5,15), (7,13), (8,9), (11,20), (14,19), (16,26), (17,18), (21,25), (22,28), (31,40), (32,37), (33,38), (34,35), (36,39), (41,44), (42,43), (46,47)]
theorem witness12 : validates 12 4 black12 white12 pairs12 = true := by decide +kernel
#print axioms witness12

def black13 : List Nat := [0, 7, 27, 47, 48]
def white13 : List Nat := [13, 19, 26, 35, 37]
def pairs13 : List Pair := [(1,2), (3,6), (4,5), (8,9), (10,15), (11,14), (12,17), (16,20), (18,21), (22,23), (24,25), (28,32), (29,34), (30,31), (33,36), (38,43), (39,42), (40,41), (44,45), (46,51), (49,50)]
theorem witness13 : validates 13 5 black13 white13 pairs13 = true := by decide +kernel
#print axioms witness13

def black14 : List Nat := [2, 6, 12, 25, 30, 44]
def white14 : List Nat := [9, 20, 22, 31, 32, 39]
def pairs14 : List Pair := [(0,10), (1,3), (4,5), (7,16), (8,23), (11,19), (13,14), (15,21), (17,18), (24,26), (27,36), (28,33), (29,37), (34,42), (35,38), (40,41), (43,52), (45,47), (46,51), (48,49), (50,55), (53,54)]
theorem witness14 : validates 14 6 black14 white14 pairs14 = true := by decide +kernel
#print axioms witness14

def black15 : List Nat := [11, 15, 26, 28, 36, 58]
def white15 : List Nat := [14, 21, 27, 34, 45, 51]
def pairs15 : List Pair := [(0,5), (1,2), (3,12), (4,6), (7,10), (8,9), (13,18), (16,17), (19,22), (20,24), (23,32), (25,30), (29,31), (33,43), (35,41), (37,47), (38,39), (40,42), (44,48), (46,52), (49,59), (50,53), (54,55), (56,57)]
theorem witness15 : validates 15 6 black15 white15 pairs15 = true := by decide +kernel
#print axioms witness15

def black16 : List Nat := [2, 4, 36, 55, 58, 62]
def white16 : List Nat := [14, 23, 25, 39, 40, 53]
def pairs16 : List Pair := [(0,1), (3,9), (5,10), (6,7), (8,11), (12,22), (13,16), (15,18), (17,19), (20,24), (21,26), (27,30), (28,43), (29,31), (32,37), (33,34), (35,44), (38,42), (41,51), (45,47), (46,52), (48,50), (49,59), (54,60), (56,57), (61,63)]
theorem witness16 : validates 16 6 black16 white16 pairs16 = true := by decide +kernel
#print axioms witness16

end EarliestBoards
