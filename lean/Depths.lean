import SmallTiles
import Transfer
import Upper7
import Upper8
import Upper9
import Upper10
import Upper11
import Simple7and10
import Simple11
import HallReplay

namespace SevenDepth
open SevenUpper SevenAdverse

theorem partial_step {h k m b} (st : PartialStops h k m b) : PartialStops h (k+1) m b := by
  induction k generalizing m b with
  | zero => exact Or.inl st
  | succ k ih =>
    rcases st with cover | later
    · exact Or.inl cover
    · right
      intro p hp
      obtain ⟨nw,q,hq,next⟩ := later p hp
      exact ⟨nw,q,hq,ih next⟩

theorem partial_mono {h i k m b} (le : i ≤ k) (st : PartialStops h i m b) :
    PartialStops h k m b := by
  induction le with
  | refl => exact st
  | step _ ih => exact partial_step ih

/-- Both interpretations of a protective pairing have this same least deadline. -/
def LeastDepth (h rounds : Nat) : Prop :=
  ∀ k, (StopsIn h k 0 0 ↔ rounds ≤ k) ∧ (PartialStops h k 0 0 ↔ rounds ≤ k)

theorem least {h s} (upper : StopsIn h (s+1) 0 0) (lower : ¬PartialStops h s 0 0) :
    LeastDepth h (s+1) := by
  intro k
  have must (x : PartialStops h k 0 0) : s+1 ≤ k := by
    by_cases small : k ≤ s
    · exact False.elim (lower (partial_mono small x))
    · omega
  exact ⟨⟨fun f => must (stops_partial f), fun le => StripBridge.depth_monotone le upper⟩,
    ⟨must, fun le => stops_partial (StripBridge.depth_monotone le upper)⟩⟩

theorem exactDepths :
    LeastDepth 7 2 ∧ LeastDepth 8 3 ∧ LeastDepth 9 4 ∧
    LeastDepth 10 4 ∧ LeastDepth 11 5 :=
  ⟨least upper7 lower7, least upper8 SevenHallReplay.lower8,
   least upper9 SevenHallReplay.lower9, least upper10 lower10, least upper11 lower11⟩


/-- Deadline in complete Maker–Breaker rounds for the paper's 4 by h local game.
    The theorem below specifies its domain, 1 ≤ h ≤ 11. -/
def rounds (h : Nat) : Nat :=
  if h ≤ 6 then 0 else if h = 7 then 2 else if h = 8 then 3 else
  if h ≤ 10 then 4 else 5

theorem allDepths {h : Nat} (pos : 1 ≤ h) (small : h ≤ 11) :
    LeastDepth h (rounds h) := by
  by_cases hs : h ≤ 6
  · intro k
    have f := smallTileUpper pos hs k
    have r : rounds h = 0 := by simp [rounds,hs]
    simp only [r, Nat.zero_le, iff_true]
    exact ⟨f,stops_partial f⟩
  · have cases : h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 := by omega
    obtain ⟨h7,h8,h9,h10,h11⟩ := exactDepths
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11

#print axioms allDepths
end SevenDepth
