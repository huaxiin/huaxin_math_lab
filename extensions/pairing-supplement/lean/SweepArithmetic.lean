import Std
/-!
Pure arithmetic in the two-ended count for the attacking sweep.
The geometric hypotheses, finite closure, and strategy invariant are
stated as inputs, not silently assumed to have been verified in Lean.
-/
namespace Sweep

def phi (i : Int) : Int :=
  if i ≤ 1 then 6 else if i ≤ 3 then 7 else if i ≤ 5 then 10 else 11

theorem monotone {i j : Int} (le : i ≤ j) : phi i ≤ phi j := by
  unfold phi
  repeat' first | split | omega

theorem bounds (i : Int) : 6 ≤ phi i ∧ phi i ≤ 11 := by
  unfold phi
  repeat' first | split | omega

-- The free capacity of the remaining n rows.
theorem identity {n s a p c k cost : Int}
    (slots : k = 4*n - s - 2*(3*n-6-3*s+a+p))
    (loss : cost = 7*s + 6*p - 4*(n-6) + 6*(a-c)) :
    22*s-10*n+60 = cost+6*c+3*k := by omega

-- Each unregistered old white stone can relieve at most four endpoint requests.
theorem pressure {c k r slots z cost : Int}
    (hide : 0 ≤ r) (inc : slots ≤ k)
    (share : z ≤ slots + 2*c + 4*r)
    (tail : phi (slots+2*c) ≤ cost) :
    3*z+phi z ≤ 3*k+6*c+cost+22*r := by
  by_cases noHidden : r = 0
  · have h := monotone (i:=z) (j:=slots+2*c) (by omega)
    omega
  · have u := bounds z
    have v := bounds (slots+2*c)
    omega

theorem lower {t h n k w s a p c unused cost r slots z : Int}
    (sumHeight : h = n+k) (sumWhite : t = s+w+r)
    (hide : 0 ≤ r) (inc : slots ≤ unused)
    (share : z ≤ slots + 2*c + 4*r)
    (space : unused = 4*n - s - 2*(3*n-6-3*s+a+p))
    (charge : cost = 7*s + 6*p - 4*(n-6) + 6*(a-c))
    (tail : phi (slots+2*c) ≤ cost)
    (bound : 12*t+10*k-22*w-3*z-phi z ≤ 49) :
    h-10 ≤ t := by
  have eq1 := identity space charge
  have eq2 := pressure hide inc share tail
  omega

theorem short_tail {h n k t w : Int} (a : h = n+k) (b : n < 7)
    (c : k ≤ w) (d : w ≤ t) : h-10 ≤ t := by omega

#print axioms lower
end Sweep

