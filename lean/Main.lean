import Transfer
import Upper11
import Rectangle

namespace SevenPaper
open QiziStrip SevenUpper StripBridge

/-- Main theorem. The first conjunct of StrongDraw is the Maker–Breaker result.
    The second provides a safe defense after an opening by the first player. -/
theorem strip_draw (h : Nat) (positive : 1 ≤ h) (small : h ≤ 11) :
    StrongDraw (@stripWin h) :=
  all_strips_of_certificate upper11 h positive small

theorem weak_defense (h : Nat) (positive : 1 ≤ h) (small : h ≤ 11) :
    HasDefense (@stripWin h) := (strip_draw h positive small).1

/-- Finite rectangles may fill immediately after the attacking move. -/
theorem rectangle_defense {w h : Nat} (pw : 0 < w) (ph : 0 < h)
    (small : w ≤ 11 ∨ h ≤ 11) : FiniteDefense (@rectWin w h) :=
  rectangleResult pw ph small weak_defense

#print axioms rectangle_defense
#print axioms strip_draw
#print axioms weak_defense
end SevenPaper
