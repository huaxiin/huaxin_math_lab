import Traces
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet

def priceTable (a b c : Int) : Int × Int :=
  match a.toNat,b.toNat,c.toNat with
  | 1, 1, 1 => (4,2)
  | 1, 1, 2 => (2,1)
  | 1, 1, 3 => (2,1)
  | 1, 1, 4 => (2,1)
  | 1, 1, 5 => (2,1)
  | 1, 2, 1 => (4,2)
  | 1, 2, 2 => (4,2)
  | 1, 2, 3 => (4,2)
  | 1, 2, 4 => (4,2)
  | 1, 3, 1 => (4,4)
  | 1, 3, 2 => (4,4)
  | 1, 3, 3 => (4,4)
  | 1, 4, 1 => (6,6)
  | 1, 4, 2 => (6,6)
  | 1, 5, 1 => (8,8)
  | 2, 1, 1 => (4,2)
  | 2, 1, 2 => (2,1)
  | 2, 1, 3 => (2,1)
  | 2, 1, 4 => (2,1)
  | 2, 1, 5 => (2,1)
  | 2, 2, 1 => (6,4)
  | 2, 2, 2 => (6,4)
  | 2, 2, 3 => (6,4)
  | 2, 2, 4 => (6,4)
  | 2, 3, 1 => (6,6)
  | 2, 3, 2 => (6,6)
  | 2, 3, 3 => (6,5)
  | 2, 4, 1 => (8,8)
  | 2, 4, 2 => (6,6)
  | 3, 1, 1 => (4,3)
  | 3, 1, 2 => (2,2)
  | 3, 1, 3 => (2,2)
  | 3, 1, 4 => (2,2)
  | 3, 1, 5 => (2,2)
  | 3, 2, 1 => (6,5)
  | 3, 2, 2 => (6,5)
  | 3, 2, 3 => (6,5)
  | 3, 2, 4 => (6,5)
  | 3, 3, 1 => (6,6)
  | 3, 3, 2 => (4,5)
  | 3, 3, 3 => (4,5)
  | 4, 1, 1 => (6,5)
  | 4, 1, 2 => (4,4)
  | 4, 1, 3 => (4,4)
  | 4, 1, 4 => (4,4)
  | 4, 1, 5 => (4,4)
  | 4, 2, 1 => (6,5)
  | 4, 2, 2 => (6,5)
  | 4, 2, 3 => (6,5)
  | 4, 2, 4 => (6,5)
  | 5, 1, 1 => (6,5)
  | 5, 1, 2 => (4,4)
  | 5, 1, 3 => (4,4)
  | 5, 1, 4 => (4,4)
  | 5, 1, 5 => (4,4)
  | _, _, _ => (0,0)

def charge (diag : Bool) (a b c e : Int) : Int :=
  if diag then
    if (1<b ∧ 1<c) ∨ (a=1 ∧ b=1) ∨ (c=1 ∧ e=1) then 1 else 0
  else
    if c=2 ∨ (c=1 ∧ e=1) then 2 else 0

def price (diag : Bool) (a b c : Int) : Int :=
  if diag then (priceTable a b c).2 else (priceTable a b c).1

def rate (diag : Bool) (a b c e : Int) : Bool :=
  decide (2*b-2 ≤ price diag a b c ∧ price diag a b c ≤ 8 ∧
    charge diag a b c e ≤ 6-2*c + price diag b c e - price diag a b c)

def test (a b c e : Int) : Bool :=
  if a+b≤6 ∧ b+c≤6 ∧ c+e≤6 ∧ (a+b+c≤7 ∨ b+c+e≤7) then
    rate false a b c e && rate true a b c e
  else true

def strides : List Int := [1,2,3,4,5]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem verified : (strides.all fun a => strides.all fun b =>
    strides.all fun c => strides.all (test a b c))=true := by
  decide +kernel

theorem priceOK (diag : Bool) {a b c e : Int} (h : valid a b c e) :
    2*b-2 ≤ price diag a b c ∧ price diag a b c ≤ 8 ∧
    charge diag a b c e ≤ 6-2*c + price diag b c e - price diag a b c := by
  have inside (i : Int) (a : 1≤i) (b : i≤5) : i ∈ strides := by
    simp [strides]; omega
  unfold valid at h
  have ma := List.all_eq_true.mp verified a (inside a (by omega) (by omega))
  have mb := List.all_eq_true.mp ma b (inside b (by omega) (by omega))
  have mc := List.all_eq_true.mp mb c (inside c (by omega) (by omega))
  have mt := List.all_eq_true.mp mc e (inside e (by omega) (by omega))
  unfold test at mt
  rw [ite_eq_left (by omega)] at mt
  have m : rate diag a b c e=true := by
    cases diag
    · exact (Bool.and_eq_true _ _ |>.mp mt).1
    exact (Bool.and_eq_true _ _ |>.mp mt).2
  exact of_decide_eq_true m

#print axioms verified
#print axioms priceOK
end Threats.Density

