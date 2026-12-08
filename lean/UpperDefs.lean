import Std

namespace SevenUpper

def cellBit (p : Nat) : Nat := 1 <<< p
def free (m b p : Nat) : Bool := ((m ||| b) &&& cellBit p) == 0
def addStone (m p : Nat) : Nat := m ||| cellBit p
def mask (ps : List Nat) : Nat := ps.foldl addStone 0

/-- Row-major cells in the 4 by h board. Enumerate the original goals only. -/
def goals (h : Nat) : List Nat :=
  let rows := (List.range h).map fun y => mask ((List.range 4).map fun x => 4*y+x)
  let ups := (List.range (h-3)).map fun y =>
    mask ((List.range 4).map fun x => 4*(y+x)+x)
  let downs := (List.range (h-3)).map fun y =>
    mask ((List.range 4).map fun x => 4*(y+(3-x))+x)
  let cols := (List.range 4).flatMap fun x => (List.range (h-6)).map fun y =>
    mask ((List.range 7).map fun t => 4*(y+t)+x)
  rows ++ ups ++ downs ++ cols

def won (h m : Nat) : Bool := (goals h).any fun e => m &&& e == e

/-- An involution on the free cells, without fixed points, with a whole
    free pair in every original goal that lacks a Breaker stone. -/
def PairCover (h m b : Nat) : Prop :=
  ∃ f : Fin (4*h) → Fin (4*h),
  (∀ p : Fin (4*h), free m b p = true →
    free m b (f p) = true ∧ f p ≠ p ∧ f (f p) = p) ∧
  (∀ e ∈ goals h, b &&& e = 0 → ∃ p : Fin (4*h), free m b p = true ∧
    e &&& cellBit p ≠ 0 ∧ e &&& cellBit (f p) ≠ 0)

/-- Position before a Maker move. Maker wins are tested before any reply. -/
def StopsIn (h : Nat) : Nat → Nat → Nat → Prop
  | 0, m, b => PairCover h m b
  | k+1, m, b => PairCover h m b ∨
    ∀ p : Fin (4*h), free m b p = true →
    won h (addStone m p) = false ∧ ∃ q : Fin (4*h),
      free (addStone m p) b q = true ∧ StopsIn h k (addStone m p) (addStone b q)

end SevenUpper
