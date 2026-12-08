import Upper

/-! Explicit boards realizing the earliest possible change to a pairing.
    Height eleven uses SevenPaper.example_pairing from the original package. -/
namespace SevenEarly
open SevenUpper

/-- Replay a chronological list of complete rounds. Check the attacker's win
    immediately, before admitting the corresponding defensive reply. -/
def legalRounds (h : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | m, b, (p,q) :: rest =>
    let next := addStone m p
    decide (p < 4*h) && free m b p && !won h next &&
      decide (q < 4*h) && free next b q && legalRounds h next (addStone b q) rest

def byPairs {n : Nat} (pairs : List (Fin n × Fin n)) (p : Fin n) : Fin n :=
  (pairs.findSome? fun (a,b) =>
    if a = p then some b else if b = p then some a else none).getD p

def Early (h n : Nat) (rounds : List (Nat × Nat)) : Prop :=
  rounds.length = n ∧ legalRounds h 0 0 rounds = true ∧
    PairCover h (mask (rounds.map Prod.fst)) (mask (rounds.map Prod.snd))

def pairs7 : List (Fin 28 × Fin 28) :=
  [(2,3),(5,13),(6,9),(7,11),(8,23),(12,15),(14,17),(16,19),
   (18,24),(20,21),(22,27),(25,26)]
def pairs8 : List (Fin 32 × Fin 32) :=
  [(2,3),(4,6),(5,13),(7,27),(8,18),(9,19),(11,14),(15,21),
   (16,17),(20,23),(22,28),(24,25),(26,31),(29,30)]
def pairs9 : List (Fin 36 × Fin 36) :=
  [(2,3),(5,6),(7,22),(8,13),(9,17),(11,14),(15,18),(16,31),
   (20,21),(23,26),(24,25),(27,34),(28,29),(30,35),(32,33)]
def pairs10 : List (Fin 40 × Fin 40) :=
  [(1,2),(5,7),(6,12),(8,18),(9,10),(11,17),(13,21),(14,19),
   (20,35),(23,26),(24,25),(27,30),(28,29),(31,38),(32,33),(34,39),(36,37)]

set_option maxRecDepth 10000

theorem earliest7 : Early 7 2 [(0,4),(1,10)] := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  apply checkPairs_sound (f := byPairs pairs7)
  decide +kernel

theorem earliest8 : Early 8 2 [(0,10),(1,12)] := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  apply checkPairs_sound (f := byPairs pairs8)
  decide +kernel

theorem earliest9 : Early 9 3 [(0,10),(1,12),(4,19)] := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  apply checkPairs_sound (f := byPairs pairs9)
  decide +kernel

theorem earliest10 : Early 10 3 [(0,15),(3,16),(4,22)] := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  apply checkPairs_sound (f := byPairs pairs10)
  decide +kernel

#print axioms earliest7
#print axioms earliest8
#print axioms earliest9
#print axioms earliest10
end SevenEarly
