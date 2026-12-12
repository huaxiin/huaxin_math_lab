import Init

/-! Integer consequences of the scan and periodic-cover certificates.

The geometric covering inequalities and the path capacity of the scan graph
are hypotheses. All counts are natural numbers. The additive forms below
avoid truncated subtraction in small heights.
-/
namespace ScanBound

/-- A successful scan before or at exhaustion. The first `r` rows contain
`b` black and `r + s` white stones. The remaining `u` rows contain `p` black
and `w` white stones. The scan graph bounds the completed prefix. -/
structure Scan (h t r u b p s w : Nat) : Prop where
  height : h = r + u
  black : t = b + p
  white : t = r + s + w
  partialRow : p ≤ 2
  capacity : b ≤ 2 * r + 2 * s + 6

variable {h t r u b p s w : Nat}

/-- The ordinary weighted cover bound suffices for the slope 5/8. -/
theorem basic (scan : Scan h t r u b p s w)
    (cover : 10 * u + 3 * p ≤ 22 * w + 60) :
    5 * h ≤ 8 * t + 51 := by
  cases scan
  omega

/-- If each disjoint 52-row block forces one unit of loss, use the worst
remainder 51. The black-free suffix estimate for f(u) is the case p = 0. -/
theorem suffix (cover : 10 * u + 3 * p + u / 52 ≤ 22 * w + 60) :
    521 * u + 156 * p ≤ 1144 * w + 3171 := by
  omega

/-- Use the extra loss only for suffixes satisfying the 52-row obstruction.
In the application any remaining black stones lie in the first suffix row. -/
theorem strengthened (scan : Scan h t r u b p s w)
    (cover : 10 * u + 3 * p + u / 52 ≤ 22 * w + 60) :
    1042 * h ≤ 1665 * t + 10702 := by
  have bound := suffix cover
  cases scan
  omega

/-- After all rows contain a white stone, the number of turns alone suffices. -/
theorem afterSweep (done : h ≤ t) :
    5 * h ≤ 8 * t + 51 ∧ 1042 * h ≤ 1665 * t + 10702 := by
  omega

/-- For positive denominator d, the bounds 521/1144 ≤ a/d ≤ 8/17
transfer to 1042/1665 ≤ 2a/(a+d) ≤ 16/25 by cross multiplication. -/
theorem slopeBounds {a d : Nat} (positive : 0 < d)
    (lower : 521 * d ≤ 1144 * a) (upper : 17 * a ≤ 8 * d) :
    0 < a + d ∧ 1042 * (a + d) ≤ 1665 * (2 * a) ∧ 25 * (2 * a) ≤ 16 * (a + d) := by
  omega

/-- On a zero-loss period, assume the decomposition into n long and j short
steps, the vertical pair count V and the vertical window balance. The final
balance is equivalent to six short steps per long step. -/
theorem neutralPeriod {H n j V : Nat} (height : H = 34 * n + 7 * j)
    (pairs : V = 4 * n) (vertical : 7 * w + 6 * V = 4 * H) :
    19 * w = 10 * H ↔ H = 76 * n ∧ j = 6 * n ∧ w = 40 * n := by
  omega

end ScanBound
