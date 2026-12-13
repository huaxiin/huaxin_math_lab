import Wings72
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

def lift (f : Map) (r : Bool) (d : Dir) (x : Square) := f (transversal r d x)

theorem centerPart {f : Map} (v : ∀ x, 0≤f x) (r : Bool) (d : Dir) (x : Square) :
    f x≤span f d (transversal r d x) := by
  have b : ∃ a : Int, (a= -2 ∨ a= -3) ∧ transversal r d x = walk x d a := by
    cases d <;> cases r <;> first | exact ⟨-2,.inl rfl,rfl⟩ | exact ⟨-3,.inr rfl,rfl⟩
  obtain ⟨a,k,t⟩ := b
  rw [t]
  have m (i : Int) := v (walk x d (a+i))
  have := m 0
  have := m 1
  have := m 2
  have := m 3
  have := m 4
  have := m 5
  simp only [span,six,addWalk]
  have j : walk x d (a+2)=x ∨ walk x d (a+3)=x := by
    rcases k with rfl|rfl
    · exact .inl (stay _ _)
    exact .inr (stay _ _)
  rcases j with j|j <;> rw [←show f _=f x from congrArg f j] <;> omega

theorem oneWing (h : valid P) (r : Bool) (d : Dir) (x : Square) :
    lift (countA P d) r d x ≤ 2-2*U P d x+lift (surplus P d) r d x := by
  have p : U P d x ≤ countU P d (transversal r d x) :=
    centerPart (f:=U P d) (fun _ => (markLim _).1) r d x
  have := localFacts h d (transversal r d x)
  have := (small P d x).2.2.2.1
  unfold lift;omega

theorem noHere (P : Paint) (r : Bool) (x : Square) (t : A P (axis r) x=0) :
    U P (other r) x+U P .up x+U P .down x=2*F P x := by
  by_cases w : P.many x <;> cases k : P.primary x <;> cases r <;>
    simp [axis,other,A,U,F,flag,k,w] at t ⊢

noncomputable def arms (P : Paint) (r : Bool) (x : Square) :=
  lift (surplus P (other r)) r (other r) x+lift (surplus P .up) r .up x+
    lift (surplus P .down) r .down x

theorem threeWings (h : valid P) (r : Bool) (x : Square) (t : A P (axis r) x=0) :
    lift (countA P (other r)) r (other r) x + lift (countA P .up) r .up x +
    lift (countA P .down) r .down x + 4*F P x ≤ 6+arms P r x := by
  have := noHere P r x t
  have := oneWing h r (other r) x
  have := oneWing h r .up x
  have := oneWing h r .down x
  unfold arms;omega

theorem armCap (h : valid P) (w : line72 (A P (axis r)) r o=0) :
    projected (A P (other r)) r (other r) o + projected (A P .up) r .up o +
    projected (A P .down) r .down o ≤ 288+line72 (arms P r) r o := by
  let f := fun x => lift (countA P (other r)) r (other r) x + lift (countA P .up) r .up x +
        lift (countA P .down) r .down x + 4*F P x
  have t : line72 f r o ≤ line72 (fun x => 6+arms P r x) r o := by
    apply upto
    intro i l u
    apply threeWings h
    have b : A P (axis r) (walk o (axis r) i)≤line72 (A P (axis r)) r o :=
      member (f:=fun i => A P (axis r) (walk o (axis r) i))
        (fun _ => (markLim _).1) l u
    have := (markLim (P.primary (walk o (axis r) i)=axis r)).1
    change 0≤A P (axis r) (walk o (axis r) i) at this
    omega
  simp only [f,acrossAdd,acrossTimes,acrossConst] at t
  have := noPrimary h w
  unfold lift countA at t
  unfold projected
  omega

theorem bandAdd (f g : Map) (r : Bool) (o : Square) :
    band (fun x => f x+g x) r o=band f r o+band g r o := by
  simp only [band,six,row,acrossAdd]
  omega

theorem bandTotal (P : Paint) (r : Bool) (o : Square) :
    band (A P (axis r)) r o+band (A P (other r)) r o+
      band (A P .up) r o+band (A P .down) r o=432 := by
  have v : (fun x => A P (axis r) x + A P (other r) x + A P .up x + A P .down x)=
      (fun _ => (1:Int)) := by
    funext x
    cases r
    · exact (weight P x).1
    simp only [axis,other,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    have := (weight P x).1;omega
  rw [←bandAdd,←bandAdd,←bandAdd,v]
  simp only [band,six,row,acrossConst];decide

theorem crossCost (h : valid P) (w : line72 (A P (axis r)) r o=0) :
    18 ≤ othersCost P r o + 3*line72 (arms P r) r o := by
  have t := armCap h w
  rw [←exactly] at t
  have := positiveDiag (A P .up) r o (fun _ => markLim _)
  have := negativeDiag (A P .down) r o (fun _ => markLim _)
  have := bandTotal P r o
  have := sideCounts h w
  omega

#print axioms armCap
#print axioms crossCost
end Threats.Density.Strict

