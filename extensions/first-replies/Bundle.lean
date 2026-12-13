import Averages
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

variable (B : Box)

theorem bundle (f : Map) (k : Int) (g : ∀ x, 0≤f x ∧ f x≤k)
    (a : Int) (n : Nat) (t : Int) (h : Int → Square → Square)
    (p : ∀ j, a≤j → j<a+n → movedBy (h j) t) :
    view B (fun x => series a (fun j => f (h j x)) n) ≤
       (view B f + (k*t)*edge B)*n ∧
    view B f*n ≤ view B (fun x => series a (fun j => f (h j x)) n)+((k*t)*edge B)*n := by
  rw [additive B a (fun j x => f (h j x)) n]
  have l := upto (a:=a) (n:=n) (f:=fun j => view B (fun x => f (h j x)))
    (g:=fun _ => view B f + k*t*edge B) (fun i w r => (shift B f k g _ t (p i w r)).1)
  have u := upto (a:=a) (n:=n) (f:=fun _ => view B f)
    (g:=fun j => view B (fun x => f (h j x))+k*t*edge B)
    (fun i w r => (shift B f k g _ t (p i w r)).2)
  rw [sumConst] at l
  rw [sumConst,sumAdd,sumConst] at u
  exact ⟨l,u⟩

theorem spanFormula (f : Map) (d : Dir) (x : Square) :
    span f d x=series 0 (fun j => f (walk x d j)) 6 := by
  simp [span,six,series]

theorem spanSum (f : Map) (k : Int) (g : ∀ x, 0≤f x ∧ f x≤k) (d : Dir) :
    view B (span f d) ≤ (view B f + (k*5)*edge B)*6 ∧
    view B f*6 ≤ view B (span f d)+((k*5)*edge B)*6 := by
  have eq : span f d = (fun x => series 0 (fun i => f (walk x d i)) 6) :=
    funext (spanFormula f d)
  rw [eq]
  exact bundle B f k g 0 6 5 (fun i x => walk x d i)
    (fun i a b => oneMove d (by omega) (by omega))

theorem quick (h : valid P) (d : Dir) :
    view B (exits P d) ≤ 33*view B (surplus P d)+4356*edge B := by
  have a := (bundle B (lo P d) 1 (fun _ => markLim _) 0 33 66
    (fun i x => walk x d i) (fun i l u => oneMove d (by omega) (by omega))).1
  have b := (bundle B (hi P d) 1 (fun _ => markLim _) 34 33 66
    (fun i x => walk x d i) (fun i l u => oneMove d (by omega) (by omega))).1
  have v := vmono B (endsLe h d)
  rw [vadd] at v
  have e : exits P d = fun x => slide33 (lo P d) d 0 x + slide33 (hi P d) d 34 x := rfl
  rw [e,vadd]
  unfold slide33
  omega

theorem surplusLim (h : valid P) (d : Dir) (x : Square) :
    0≤surplus P d x ∧ surplus P d x≤12 := by
  have := localFacts h d x;omega

theorem groupSum (h : valid P) (r : Bool) (i : Int) (l : -3≤i) (u : i≤3) :
    view B (fun o => groups (surplus P (axis r)) r (walk o (other r) i))
       ≤(view B (surplus P (axis r))+828*edge B)*12 := by
  exact (bundle B (surplus P (axis r)) 12 (surplusLim h _) 0 12 69
    (fun j x => walk (walk x (other r) i) (axis r) (6*j)) (by
      intro j a b
      exact compose (oneMove (axis r) (t:=66) (by omega) (by omega))
        (oneMove (other r) l u) (by decide))).1

theorem sideSum (h : valid P) (r : Bool) :
    view B (othersCost P r) ≤ 60*view B (surplus P (axis r))+49680*edge B := by
  have l := groupSum B h r
  have := l (-2) (by decide) (by decide)
  have := l (-1) (by decide) (by decide)
  have := l 1 (by decide) (by decide)
  have := l 2 (by decide) (by decide)
  have := l 3 (by decide) (by decide)
  have v : othersCost P r=fun x => othersCost P r x := rfl
  rw [v]
  simp only [othersCost,vadd]
  omega

#print axioms spanSum
#print axioms quick
#print axioms sideSum
end Threats.Density.Strict

