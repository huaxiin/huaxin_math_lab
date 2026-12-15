module
public import White

@[expose] public section
/-! The 36 cells of the standard tile, numbered x + 4*y.
A mask denotes the set of its one bits. No goals are read from a file. -/
namespace Braid
open Contacts

def columns : Game :=
  (List.range 4).flatMap fun x =>
    let k := if x < 2 then 4 else 5
    [line x 4 k, line (x + 4*k) 4 (9-k)]

def targets : Game := across 9 ++ columns ++
  [cardMask [2,5,8], cardMask [1,6,11], cardMask [24,29,34],
   cardMask [1,4], cardMask [27,30]]

def reply (b : Nat) : Nat :=
  if b = 1 ∨ b = 8 then 4 else
  if b = 24 ∨ b = 30 then 27 else
  if b = 27 ∨ b = 29 then 30 else 1

theorem size_targets : targets.length = 34 := by decide

theorem in_tile {e i} (he : e ∈ targets) (hi : Has e i) : i < 36 := by
  have h : Has (support targets) i := has_support.mpr ⟨e,he,hi⟩
  have v : support targets < 2^36 := by decide
  have le := Nat.ge_two_pow_of_testBit h
  exact Nat.lt_of_not_ge fun n =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) n) le) v

theorem legal_reply (b : Nat) : reply b ≠ b ∧ reply b < 36 := by
  unfold reply
  split
  · omega
  split
  · omega
  split <;> omega

/-- Only the 36 concrete first moves need a certificate. Moves outside
the tile in the abstract game are dominated by move 0. -/
theorem tile_of_openings
    (h : ∀ b < 36, Safe (turn targets b (reply b))) : Safe targets := by
  apply from_answers
  intro b
  by_cases hb : b < 36
  · exact ⟨reply b,(legal_reply b).1,h b hb⟩
  · apply weaker (b:=0) ⟨reply 0,(legal_reply 0).1,h 0 (by decide)⟩
    exact fun _ he hi => False.elim (hb (in_tile he hi))

end Braid
