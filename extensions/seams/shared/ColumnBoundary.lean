import Std

namespace ColumnBoundary

/-- Possible centre rows of the vertical sevens containing a given pair. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Contains (p : Span) (c : Nat) : Prop := p.lo ≤ c ∧ c ≤ p.hi
def Crosses (p : Span) (s : Nat) : Prop := p.lo < s ∧ s ≤ p.hi

theorem extrema (p : Span) (ps : List Span) :
    ∃ l ∈ p :: ps, ∃ r ∈ p :: ps, ∀ q ∈ p :: ps, l.lo ≤ q.lo ∧ q.hi ≤ r.hi := by
  induction ps generalizing p with
  | nil => exact ⟨p, by simp, p, by simp, by simp⟩
  | cons a as ih =>
    obtain ⟨l, hl, r, hr, bounds⟩ := ih a
    let left := if p.lo ≤ l.lo then p else l
    let right := if r.hi ≤ p.hi then p else r
    have hl' : left ∈ p :: a :: as := by
      dsimp [left]; split <;> simp_all
    have hr' : right ∈ p :: a :: as := by
      dsimp [right]; split <;> simp_all
    refine ⟨left, hl', right, hr', ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with h | h
    · subst q
      constructor
      · dsimp [left]; split <;> omega
      · dsimp [right]; split <;> omega
    · obtain ⟨lo, hi⟩ := bounds q h
      constructor
      · dsimp [left]; split <;> omega
      · dsimp [right]; split <;> omega

/-- Of any nonempty family of crossing spans, one suffices on the left and
one on the right. If these are different their pairs may be assigned locally. -/
theorem two_extreme_spans (p : Span) (ps : List Span) (s : Nat)
    (crossing : ∀ q ∈ p :: ps, Crosses q s) :
    ∃ l ∈ p :: ps, ∃ r ∈ p :: ps, ∀ q ∈ p :: ps, ∀ c, Contains q c →
       (c < s → Contains l c) ∧ (s ≤ c → Contains r c) := by
  obtain ⟨l, hl, r, hr, bounds⟩ := extrema p ps
  refine ⟨l, hl, r, hr, ?_⟩
  intro q hq c hc
  obtain ⟨lo, hi⟩ := bounds q hq
  obtain ⟨_, ls⟩ := crossing l hl
  obtain ⟨rs, _⟩ := crossing r hr
  obtain ⟨qc, cq⟩ := hc
  constructor <;> intro side <;> constructor <;> omega

def generalStates : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * generalStates (n+1) + (n+1) * generalStates n

theorem largest_state_counts :
    generalStates 24 = 1227820993510153 ∧
    2^6 + 15 * 2^4 = 304 ∧ 304^4 = 8540717056 ∧
    64 * 304^3 = 1798045696 := by decide +kernel

#print axioms two_extreme_spans
#print axioms largest_state_counts
end ColumnBoundary
