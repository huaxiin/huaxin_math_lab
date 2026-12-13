import Std

/-!
Arithmetic consequences of the two height formulas in sections 8 and 9.
The combinatorial lower bounds and the construction of witnesses are separate
inputs. Missing short heights are set to zero for the periodic sequence.
-/
namespace BoundaryPeriods

def marked (n : Nat) (xs : List Nat) : Nat := if n ∈ xs then 1 else 0

def opened (h : Nat) : Nat :=
  if h < 7 then 0 else
    (10*h - 32)/19 + marked (h%76) [5, 41, 43, 60, 62]
      + marked h [14, 20, 22, 35, 56, 77, 98] - marked h [11, 45, 60, 66]

def closed (h : Nat) : Nat :=
  if h < 7 then 0 else
    (10*h + 18)/19 + marked (h%76) [9, 11, 15, 17, 19, 24, 30, 32, 36, 38, 45, 51, 53, 57, 66, 70, 72, 74]
      + marked h [8, 16, 22, 29, 37, 43, 50, 58, 64, 71, 79, 92, 113, 134, 155, 231]

def gap (h : Nat) : Nat := closed h - opened h

def Shift (f : Nat → Nat) (start period increment : Nat) : Prop :=
  ∀ h, start ≤ h → f (h + period) = f h + increment

private theorem above {k bound : Nat} {xs : List Nat} (high : bound ≤ k)
    (below : xs.all (· < bound) = true) : marked k xs = 0 := by
  unfold marked
  apply ite_eq_right
  intro mem
  have lt := List.all_eq_true.mp below k mem
  simp at lt
  omega

theorem openShift : Shift opened 99 76 40 := by
  intro h hge
  have high : ∀ k, 99 ≤ k → opened k =
      (10*k - 32)/19 + marked (k%76) [5, 41, 43, 60, 62] := by
    intro k hk
    unfold opened
    rw [ite_eq_right (by omega)]
    have plus : marked k [14, 20, 22, 35, 56, 77, 98] = 0 := by
      exact above hk (by decide)
    have minus : marked k [11, 45, 60, 66] = 0 := by
      exact above hk (by decide)
    rw [plus, minus, Nat.add_zero, Nat.sub_zero]
  rw [high (h+76) (by omega), high h hge, Nat.add_mod_right]
  omega

theorem closedShift : Shift closed 232 76 40 := by
  intro h hge
  have high : ∀ k, 232 ≤ k → closed k = (10*k + 18)/19 +
      marked (k%76) [9, 11, 15, 17, 19, 24, 30, 32, 36, 38, 45, 51, 53, 57, 66, 70, 72, 74] := by
    intro k hk
    unfold closed
    rw [ite_eq_right (by omega)]
    have plus : marked k [8, 16, 22, 29, 37, 43, 50, 58, 64, 71, 79, 92, 113, 134, 155, 231] = 0 := by
      exact above hk (by decide)
    rw [plus, Nat.add_zero]
  rw [high (h+76) (by omega), high h hge, Nat.add_mod_right]
  omega

theorem gapShift : Shift gap 232 76 0 := by
  intro h hge
  unfold gap
  rw [closedShift h hge, openShift h (by omega)]
  omega

/-- Iterating a shift never leaves the specified tail. -/
theorem Shift.iterate {f start p c} (s : Shift f start p c) (h k : Nat) (hh : start ≤ h) :
    f (h + k*p) = f h + k*c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, s _ (by omega), ih, Nat.add_assoc]

/-- A single distinguished phase of the centered sequence rules out every
shift whose residue modulo 76 is nonzero, even with a different start. -/
theorem exactPeriod {f start inc} (s : Shift f start 76 inc) (base : start ≤ 328)
    (unique : ∀ j : Fin 76,
      76 * f (328 + j.val) = 76 * f 328 + j.val * inc → j.val = 0)
    {first p c} (other : Shift f first p c) : 76 ∣ p ∧ 76*c = p*inc := by
  let h := 328 + first*76
  have late : first ≤ h := by unfold h; omega
  have tail : start ≤ h := by omega
  have slope : 76*c = p*inc := by
    have left := other.iterate h 76 late
    have right := s.iterate h p tail
    rw [Nat.mul_comm p 76] at right
    omega
  let j : Fin 76 := ⟨p%76, Nat.mod_lt _ (by decide)⟩
  have step := other h late
  have expand : h + p = 328 + j.val + (first + p/76)*76 := by
    dsimp [h, j]
    omega
  rw [expand, s.iterate _ _ (by omega), s.iterate 328 first base] at step
  have zero : j.val = 0 := by
    apply unique j
    have eq : p*inc = j.val*inc + 76*((p/76)*inc) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      dsimp [j]
      omega
    rw [Nat.add_mul] at step
    omega
  exact ⟨Nat.dvd_of_mod_eq_zero zero, slope⟩

/-- The exceptional shift immediately before each claimed start fails. -/
theorem openExact {first p c} (other : Shift opened first p c) :
    76 ∣ p ∧ 76*c = p*40 ∧ (p = 76 → 99 ≤ first) := by
  obtain ⟨divides, slope⟩ := exactPeriod openShift (by decide) (by decide +kernel) other
  refine ⟨divides, slope, ?_⟩
  intro hp
  apply Classical.byContradiction
  intro early
  have failure : opened (98+76) ≠ opened 98 + 40 := by decide
  exact failure (by rw [← hp, other 98 (by omega), show c = 40 by omega])

theorem closedExact {first p c} (other : Shift closed first p c) :
    76 ∣ p ∧ 76*c = p*40 ∧ (p = 76 → 232 ≤ first) := by
  obtain ⟨divides, slope⟩ := exactPeriod closedShift (by decide) (by decide +kernel) other
  refine ⟨divides, slope, ?_⟩
  intro hp
  apply Classical.byContradiction
  intro early
  have failure : closed (231+76) ≠ closed 231 + 40 := by decide
  exact failure (by rw [← hp, other 231 (by omega), show c = 40 by omega])

theorem gapExact {first p c} (other : Shift gap first p c) :
    76 ∣ p ∧ c = 0 ∧ (p = 76 → 232 ≤ first) := by
  obtain ⟨divides, slope⟩ := exactPeriod gapShift (by decide) (by decide +kernel) other
  have noDrift : c = 0 := by omega
  refine ⟨divides, noDrift, ?_⟩
  intro hp
  apply Classical.byContradiction
  intro early
  have failure : gap (231+76) ≠ gap 231 + 0 := by decide
  exact failure (by rw [← hp, other 231 (by omega), noDrift])

#print axioms openExact
#print axioms closedExact
#print axioms gapExact
end BoundaryPeriods
