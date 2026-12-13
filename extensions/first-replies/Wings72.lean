import Axes72
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

def forward (f : Map) (r : Bool) (d : Dir) (o : Square) (l : Int) :=
  line72 (fun x => f (walk x d l)) r o

theorem offRow (f : Map) (r : Bool) (d : Dir) (o : Square) (l : Int)
    (g : ∀ x, 0≤f x ∧ f x≤1)
    (a b t : Int) (u : -t≤b) (v : b≤t)
    (eq : ∀ z, walk z d l=walk (walk z (other r) a) (axis r) b) :
    row f r o a≤forward f r d o l+t := by
  let q := fun i => f (walk (walk o (other r) a) (axis r) i)
  have w := (byShift 1 q (fun i => g _) 0 72 b t u v).2
  rw [Int.one_mul] at w
  have p : (fun i => q (i+b)) = (fun i => f (walk (walk o (axis r) i) d l)) := by
    funext i
    unfold q
    rw [eq,commute o (axis r) (other r),addWalk]
  rw [p] at w
  exact w

def transversal (r : Bool) (d : Dir) (o : Square) :=
  match d with
  | .down => walk o d (if r then -2 else -3)
  | _ => walk o d (-2)

def projected (f : Map) (r : Bool) (d : Dir) (o : Square) :=
  line72 (fun x => span f d (transversal r d x)) r o

theorem proj (f : Map) (r : Bool) (d : Dir) (o : Square) (a : Int)
    (eq : ∀ z, transversal r d z=walk z d a) :
    projected f r d o=forward f r d o a+forward f r d o (a+1)+
    forward f r d o (a+2)+forward f r d o (a+3)+forward f r d o (a+4)+
    forward f r d o (a+5) := by
  simp only [projected,span,six,eq,addWalk,Int.add_zero,acrossAdd,forward]

theorem exactly (f : Map) (r : Bool) (o : Square) :
    band f r o=projected f r (other r) o := by
  have w (z) : transversal r (other r) z=walk z (other r) (-2) := by cases r <;> rfl
  have e (a) : row f r o a=forward f r (other r) o a := by
    apply uptoEq
    intro i _ _
    simp only [commute o (other r) (axis r)]
  rw [proj _ _ _ _ _ w]
  simp only [band,six,e]
  rfl

theorem positiveDiag (f : Map) (r : Bool) (o : Square) (g : ∀ x, 0≤f x ∧ f x≤1) :
    band f r o ≤ projected f r .up o+9 := by
  have eq (a) (z) : walk z .up a=walk (walk z (other r) a) (axis r) a := by
    cases r <;> rfl
  have k (a t) (l : -t≤a) (u : a≤t) :=
    offRow f r .up o a g a a t l u (eq a)
  have := k (-2) 2 (by decide) (by decide)
  have := k (-1) 1 (by decide) (by decide)
  have := k 0 0 (by decide) (by decide)
  have := k 1 1 (by decide) (by decide)
  have := k 2 2 (by decide) (by decide)
  have := k 3 3 (by decide) (by decide)
  rw [proj f r .up o (-2) (fun _ => rfl)]
  simp [band,six]
  omega

theorem negativeDiag (f : Map) (r : Bool) (o : Square) (g : ∀ x, 0≤f x ∧ f x≤1) :
    band f r o ≤ projected f r .down o+9 := by
  have eq (a : Int) (z) :
      walk z .down (if r then a else -a)=walk (walk z (other r) a) (axis r) (-a) := by
    cases r <;> simp [axis,other,walk] <;> omega
  have k (a t : Int) (l : -t≤ -a) (u : -a≤t) :=
    offRow f r .down o _ g a (-a) t l u (eq a)
  have a := k (-2) 2 (by decide) (by decide)
  have b := k (-1) 1 (by decide) (by decide)
  have c := k 0 0 (by decide) (by decide)
  have e := k 1 1 (by decide) (by decide)
  have h := k 2 2 (by decide) (by decide)
  have l := k 3 3 (by decide) (by decide)
  rw [proj f r .down o (if r then -2 else -3) (fun _ => rfl)]
  cases r <;> simp [band,six] at a b c e h l ⊢ <;> omega

#print axioms positiveDiag
#print axioms negativeDiag
end Threats.Density.Strict

