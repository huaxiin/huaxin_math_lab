import Bound14
namespace Flex
namespace Grid
abbrev Pt := Nat × Nat
inductive Dir where
  | east | north | rise | fall
  deriving DecidableEq

def tag : Dir → Pt → Int
  | .east, p => p.2
  | .north, p => p.1
  | .rise, p => (p.1:Int)-p.2
  | .fall, p => (p.1:Int)+p.2

def axis : Dir → Pt → Nat
  | .east, p => p.1
  | _, p => p.2

structure Window where
  dir : Dir
  fixed : Int
  lo : Nat
  deriving DecidableEq

namespace Window
def covers (w : Window) (r : Nat) (p : Pt) :=
  tag w.dir p = w.fixed ∧ w.lo ≤ axis w.dir p ∧ axis w.dir p ≤ w.lo+r

def phase (w : Window) (r : Nat) := w.lo % r

variable {a b u v : Window} {p q z : Pt} {r : Nat}
theorem lineUnique {d e : Dir} (n : p≠q)
    (a : tag d p = tag d q) (b : tag e p = tag e q) : d=e := by
  cases p;cases q;cases d <;> cases e <;> simp [tag] at * <;> omega

theorem sameAxis {d : Dir} (t : tag d p = tag d q) (a : axis d p = axis d q) :
    p=q := by
  cases p;cases q;cases d <;> simp [tag,axis] at * <;> omega

theorem separated {i j : Nat} (h : i%r=j%r) : i=j ∨ i+r≤j ∨ j+r≤i := by
  have u := Nat.mod_add_div i r
  have v := Nat.mod_add_div j r
  by_cases a : i/r<j/r
  · have t := Nat.mul_le_mul_left r (show i/r+1≤j/r from a)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  by_cases b : j/r<i/r
  · have t := Nat.mul_le_mul_left r (show j/r+1≤i/r from b)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  have e : i/r=j/r := by omega
  rw [e] at u
  omega

theorem intersection (h : a.phase r = b.phase r) (p₁ : a.covers r p)
    (q₁ : a.covers r q) (p₂ : b.covers r p) (q₂ : b.covers r q) (n : p≠q) : a=b := by
  have d := lineUnique n (p₁.1.trans q₁.1.symm) (p₂.1.trans q₂.1.symm)
  have g := separated h
  have c := mt (sameAxis (p₁.1.trans q₁.1.symm)) n
  cases a;cases b
  simp only [covers] at p₁ q₁ p₂ q₂
  simp only at d g c
  simp only [Window.mk.injEq]
  rw [d] at p₁ q₁ c ⊢
  exact ⟨rfl,p₁.1.symm.trans p₂.1,by omega⟩

/-- An outside point on the extension can see at most the near endpoint. -/
theorem endpoint (h : a.phase r = b.phase r) (outside : ¬a.covers r z)
    (same : tag a.dir z = a.fixed) (p₁ : a.covers r p) (p₂ : b.covers r p)
    (z₂ : b.covers r z) :
    (axis a.dir z < a.lo ∧ axis a.dir p = a.lo) ∨
    (a.lo+r < axis a.dir z ∧ axis a.dir p = a.lo+r) := by
  have n : z≠p := fun e => outside (e.symm ▸ p₁)
  have d := lineUnique n (same.trans p₁.1.symm) (z₂.1.trans p₂.1.symm)
  have g := separated h
  unfold covers at *
  rw [← d] at p₂ z₂
  omega
theorem distinctDirections {d e i j k : Dir}
    (a : d≠e) (b : d≠i) (c : d≠j) (f : d≠k)
    (g : e≠i) (u : e≠j) (v : e≠k) (w : i≠j) (x : i≠k) (y : j≠k) :
    False := by
  cases d <;> cases e <;> first | contradiction | skip
  all_goals cases i <;> first | contradiction | skip
  all_goals cases j <;> first | contradiction | skip
  all_goals cases k <;> contradiction


#print axioms intersection
end Window
end Flex.Grid
