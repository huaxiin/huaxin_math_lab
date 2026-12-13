import Observed
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}


theorem sumAgree (a : Int) (m : Nat) (f g : Int → Int)
    (w : ∀ i, a≤i → i<a+m → f i=g i) :
    series a f m=series a g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [series,series,ih (fun i l u => w i l (by omega)),w _ (by omega) (by omega)]

theorem count (W : Player X S) (s : X) (a b : Int) (m n : Nat)
    (k : ∀ i j, a≤i → i<a+m → b≤j → j<b+n → clear W s (i,j)) :
    (m:Int)*n ≤ 9*area a b m n (fun x => flag (bends W s x))+12*((m:Int)+n) := by
  have u : area a b m n (fun x => flag (manyWays (padded W s) x)) =
           area a b m n (fun x => flag (bends W s x)) := by
    unfold area
    apply sumAgree
    intro i l t
    apply sumAgree
    intro j y z
    simp [manyWays,padded,bends,k i j l t y z]
  rw [← u]
  exact ninth _ (twoEvery W s) a b m n

theorem emptyRectangle (W : Player X S) (s : X) (a b : Int) (m n : Nat)
    (k : ∀ i j, a-2≤i → i<a+m+2 → b-2≤j → j<b+n+2 →
       S (i,j) ∧ W.board s (i,j)=free) :
    (m:Int)*n ≤ 9*area a b m n (fun x => flag (bends W s x))+12*((m:Int)+n) := by
  apply count
  intro i j p q r t d z l h
  cases d <;> simp only [walk] <;> apply k <;> omega

theorem strip (h : Int) (W : Player X (Speed.strip h)) (s : X)
    (e : W.board s=(fun _ => free)) (a b : Int) (m n : Nat)
    (u : 2≤b) (v : b+n≤h-2) :
    (m:Int)*n ≤ 9*area a b m n (fun x => flag (bends W s x))+12*((m:Int)+n) := by
  apply emptyRectangle
  intro i j _ _ _ _
  rw [e]
  exact ⟨by unfold Speed.strip;dsimp;omega,rfl⟩

#print axioms count
#print axioms emptyRectangle
#print axioms strip
end Threats.Test

