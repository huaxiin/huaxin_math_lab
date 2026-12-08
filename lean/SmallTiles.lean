import Upper

namespace SevenUpper

/-- Mate tables indexed by row-major cell 4*y+x. Each row of the definition
    describes one whole board, including both orientations of the diagonals. -/
private def shortTable : Nat → Array Nat
  | 1 => #[1, 0, 3, 2]
  | 2 => #[1, 0, 3, 2, 5, 4, 7, 6]
  | 3 => #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]
  | 4 => #[1, 0, 7, 12, 6, 10, 4, 2, 9, 8, 5, 15, 3, 14, 13, 11]
  | 5 => #[1, 0, 11, 12, 6, 10, 4, 16, 9, 8, 5, 2, 3, 15, 19, 13, 7, 18, 17, 14]
  | 6 => #[10, 2, 1, 6, 5, 4, 3, 13, 9, 8, 0, 20, 15, 7, 19, 12, 17, 16, 23, 14, 11, 22, 21, 18]
  | _ => #[]

private def shortMate (h : Nat) (p : Fin (4*h)) : Fin (4*h) :=
  let q := (shortTable h)[p.val]?.getD p.val
  if hq : q < 4*h then ⟨q,hq⟩ else p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smallTilePairing {h : Nat} (pos : 1 ≤ h) (small : h ≤ 6) :
    PairCover h 0 0 := by
  apply checkPairs_sound (f := shortMate h)
  have hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For every positive short height at most six the local pairing is ready
    on the empty board, and therefore meets every numerical round budget. -/
theorem smallTileUpper {h : Nat} (pos : 1 ≤ h) (small : h ≤ 6) (k : Nat) :
    StopsIn h k 0 0 := by
  cases k with
  | zero => exact smallTilePairing pos small
  | succ k => exact Or.inl (smallTilePairing pos small)

#print axioms smallTilePairing
#print axioms smallTileUpper
end SevenUpper

