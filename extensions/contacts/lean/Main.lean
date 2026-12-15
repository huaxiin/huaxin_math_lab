module
public import Receipts
public import Band24
public import Windows
public import Internal
public import Events

public section
/-! Discharge the local hypotheses against the particular replayed games.
There is no hypothesis about a solver or an imported table of outcomes. -/
namespace Contacts

set_option maxHeartbeats 2000000 in
theorem checked : libraryOK := Proofs.validated

theorem fixed_windows (k : Nat) : Before k ↔ k ≤ 11 := before_iff checked k

theorem adaptive_windows (k : Nat) : After k ↔ k ≤ 17 := after_iff checked k

theorem internal_choices (b : Fin 32) (a : Fin 256) :
    Answer (core ++ choose a) b ↔ b.val ∉ exceptions ∨ admissible a = true :=
  options checked b a

theorem one_pair (b : Fin 32) : Answer ((H ++ [P]) ++ ins) b :=
  rescue_all checked b

/-- Exact worst-case total of lost internal sevens, under the stated
commitments. The play here continues after a loss is scored. -/
theorem loss_budget (t : Layout) (r : Nat) :
    t.keeps r ↔ t.permitted ∧ (t.n + t.m + 1) / 2 ≤ r :=
  Layout.exact_of_rules (rules checked) t r

#print axioms checked
#print axioms fixed_windows
#print axioms adaptive_windows
#print axioms internal_choices
#print axioms one_pair
#print axioms loss_budget
end Contacts
