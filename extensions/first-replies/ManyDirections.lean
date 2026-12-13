import Global72
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

variable (B : Box)
theorem paid (P : Paint) (d : Dir) :
    view B (surplus P d) ≤
      6*view B (score P d) - 6*size B + 90*edge B := by
  have e : surplus P d = (fun x => span (score P d) d x-6) := rfl
  have a : view B (surplus P d)=view B (span (score P d) d) - 6*size B := by
    rw [e,vsub,vconst]
  have := (spanSum B (score P d) 3 (fun x =>
    ⟨(small P d x).2.2.2.2.1,(small P d x).2.2.2.2.2.1⟩) d).1
  omega

theorem upper (P : Paint) :
    Q B P ≤ 36*view B (F P)-6*size B+360*edge B := by
  have e : (fun x => score P .hori x+score P .vert x+score P .up x+score P .down x) =
      (fun x => 3+6*F P x) := funext fun x => (weight P x).2.2
  have a := congrArg (view B) e
  simp only [vadd,vconst,vscale] at a
  have := paid B P .hori
  have := paid B P .vert
  have := paid B P .up
  have := paid B P .down
  unfold Q
  omega

theorem combined (h : valid P) :
    147*size B≤881*view B (F P)+47947*edge B := by
  have := lower B h
  have := upper B P
  omega

/-- Any defense against the actual seven-cell windows has two-direction
    responses at density at least 147/881. The finite inequality holds
    for every translated rectangle. -/
theorem manyDirections {X : Type} (W : Player X (fun _ => True)) (s : X)
    (e : W.board s=(fun _ => free)) (a b : Int) (m n : Nat) :
    147*((m:Int)*n) ≤
      881*area a b m n (fun x => flag (responsive W s x))+47947*((m:Int)+n) := by
  obtain ⟨P,h,g⟩ := paint W s e
  have p := combined ⟨a,b,m,n⟩ h
  have q : F P=(fun x => flag (responsive W s x)) := by unfold F;rw [g]
  rw [q] at p
  exact p

#print axioms combined
#print axioms manyDirections
end Threats.Density.Strict

