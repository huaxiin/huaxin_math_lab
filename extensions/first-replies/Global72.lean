import Bundle
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

variable (B : Box)

theorem crossMoves (d : Dir) (r : Bool) : movedBy (transversal r d) 3 := by
  cases d <;> cases r <;> unfold transversal <;>
    first | apply oneMove <;> decide | (simp only [ite_true,ite_false,Bool.false_eq_true];apply oneMove <;> decide)

theorem armSum (h : valid P) (r : Bool) (d : Dir) :
    view B (line72 (lift (surplus P d) r d) r) ≤
    72 * view B (surplus P d) + 63936 * edge B := by
  have a := (bundle B (surplus P d) 12 (surplusLim h _) 0 72 74
    (fun j x => transversal r d (walk x (axis r) j)) (by
      intro j a b
      exact compose (crossMoves d r)
        (oneMove (axis r) (t:=71) (by omega) (by omega)) (by decide))).1
  have v : view B (line72 (lift (surplus P d) r d) r) ≤
      (view B (surplus P d)+12*74*edge B)*72 := a
  omega

theorem wingsSum (h : valid P) (r : Bool) :
    view B (line72 (arms P r) r) ≤
      72*(view B (surplus P (other r))+view B (surplus P .up)+view B (surplus P .down))
       +191808*edge B := by
  have e : line72 (arms P r) r = fun x =>
      line72 (lift (surplus P (other r)) r (other r)) r x+
      line72 (lift (surplus P .up) r .up) r x+
      line72 (lift (surplus P .down) r .down) r x := by
    funext x
    unfold arms
    rw [acrossAdd,acrossAdd]
  rw [e,vadd,vadd]
  have := armSum B h r (other r)
  have := armSum B h r .up
  have := armSum B h r .down
  omega

theorem oneAxis (h : valid P) (r : Bool) :
    18*view B (unmarked P (axis r)) ≤
      654*view B (surplus P (axis r))+
      216*(view B (surplus P (other r))+view B (surplus P .up)+view B (surplus P .down))+
      704106*edge B := by
  have a := vmono B (transversalBound h r)
  simp only [vadd,vscale] at a
  have := (shift B (unmarked P (axis r)) 1 (fun _ => markLim _)
    _ 33 (oneMove (axis r) (a:=33) (by decide) (by decide))).2
  have := quick B h (axis r)
  have := sideSum B h r
  have := wingsSum B h r
  omega

noncomputable def Q (B : Box) (P : Paint) :=
  view B (surplus P .hori)+view B (surplus P .vert)+
  view B (surplus P .up)+view B (surplus P .down)

theorem bothAxes (h : valid P) :
    6*(view B (unmarked P .hori)+view B (unmarked P .vert)) ≤
      290*(view B (surplus P .hori)+view B (surplus P .vert))+
      144*(view B (surplus P .up)+view B (surplus P .down))+469404*edge B := by
  have a := oneAxis B h true
  have b := oneAxis B h false
  simp [axis,other] at a b
  omega

theorem axialTotal (h : valid P) (d : Dir) :
    6*view B (U P d) ≤
      3*view B (unmarked P d)+2*view B (surplus P d)+30*edge B := by
  have b (x) : countU P d x≤3*unmarked P d x+2*surplus P d x := by
    have := localFacts h d x;omega
  have a := vmono B b
  rw [vadd,vscale,vscale] at a
  change view B (span (U P d) d) ≤ 3*view B (unmarked P d)+2*view B (surplus P d) at a
  have := (spanSum B (U P d) 1 (fun _ => markLim _) d).2
  omega

theorem lower (h : valid P) :
    6*view B (F P) ≤ 147*Q B P + 234762*edge B := by
  have a := vmono B (f:=F P) (g:=fun x => U P .hori x+U P .vert x) (fun x => (weight P x).2.1)
  rw [vadd] at a
  have := bothAxes B h
  have := axialTotal B h .hori
  have := axialTotal B h .vert
  have := vpos B (h .up)
  have := vpos B (h .down)
  unfold Q;omega

#print axioms oneAxis
#print axioms lower
end Threats.Density.Strict

