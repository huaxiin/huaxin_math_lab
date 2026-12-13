import BoxSum
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}

noncomputable def flexible (M : Square → Prop) (a b : Int) (m n : Nat) :=
  area a b m n (fun x => flag (¬M x))

/-- A quantitative restriction, for every translated finite rectangle,
    on any defense with possibly coinciding no-white commitments. -/
theorem twoSeventeenths (u : Closed (loss lines) I) (v : committed I M p false)
    (a b : Int) (m n : Nat) :
    2*((m:Int)*n) ≤ 17*flexible M a b m n + 28*((m:Int)+n) := by
  have w := boxMono a b m n (f:=fun _ => 2) (divergence u v)
  rw [boxConst] at w
  simp only [boxAdd,boxScale] at w
  have := horizontal a b m n _ (valueLim u (loaded u v .hori) false)
  have := vertical a b m n _ (valueLim u (loaded u v .vert) false)
  have := rising a b m n _ (plusLim u v)
  have := falling a b m n _ (minusLim u v)
  unfold flexible
  omega

theorem withIncoming (u : Closed (loss lines) I) (v : committed I M p false)
    (a b : Int) (m n : Nat) :
    2*((m:Int)*n) + 5*area a b m n (hitBy p M) ≤ 17*flexible M a b m n + 28*((m:Int)+n) := by
  have w := boxMono a b m n (f:=fun x => 2+5*hitBy p M x) (divergenceStrong u v)
  simp only [boxAdd,boxScale,boxConst] at w
  have := horizontal a b m n _ (valueLim u (loaded u v .hori) false)
  have := vertical a b m n _ (valueLim u (loaded u v .vert) false)
  have := rising a b m n _ (plusLim u v)
  have := falling a b m n _ (minusLim u v)
  unfold flexible
  omega

#print axioms withIncoming
theorem strictSquare (u : Closed (loss lines) I) (v : committed I M p false)
    (a b : Int) (n : Nat) :
    2*((n:Int)*n) ≤ 17*flexible M a b n n + 56*n := by
  have := twoSeventeenths u v a b n n
  omega

#print axioms twoSeventeenths
#print axioms strictSquare
end Threats.Density

