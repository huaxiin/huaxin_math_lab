import Series
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

/-- False tests a row and true a column. -/
def axis (r : Bool) : Dir := if r then .vert else .hori
def other (r : Bool) : Dir := axis (!r)
def atCell (o : Square) (r : Bool) (i j : Int) :=
  walk (walk o (axis r) i) (other r) j
def line72 (f : Map) (r : Bool) (x : Square) :=
  series 0 (fun i => f (walk x (axis r) i)) 72
def row (f : Map) (r : Bool) (o : Square) (j : Int) :=
  line72 f r (walk o (other r) j)
def band (f : Map) (r : Bool) (o : Square) :=
  six fun j => row f r o (j-2)
def groups (f : Map) (r : Bool) (o : Square) :=
  series 0 (fun t => f (walk o (axis r) (6*t))) 12

theorem commute (o : Square) (d e : Dir) (i j : Int) :
    walk (walk o d i) e j=walk (walk o e j) d i := by
  cases d <;> cases e <;> apply Prod.ext <;> simp only [walk] <;> omega

theorem lineDecomp (f : Map) (r : Bool) (o : Square) :
    line72 f r o = groups (span f (axis r)) r o := by
  unfold line72 groups
  rw [regroup _ 12]
  simp only [span,addWalk]

theorem acrossAdd (f g : Map) (r : Bool) (o : Square) :
    line72 (fun x => f x+g x) r o=line72 f r o+line72 g r o := sumAdd _ _ _ _

theorem acrossTimes (k : Int) (f : Map) (r : Bool) (o : Square) :
    line72 (fun x => k*f x) r o=k*line72 f r o := sumScale _ _ _ _

theorem acrossConst (k : Int) (r : Bool) (o : Square) :
    line72 (fun _ => k) r o=k*72 := sumConst _ _ _

theorem acrossLe {f g : Map} (r : Bool) (o : Square) (h : ∀ x, f x≤g x) :
    line72 f r o≤line72 g r o := sumMono _ _ (fun _ => h _)

theorem acrossPos {f : Map} (r : Bool) (o : Square) (h : ∀ x, 0≤f x) :
    0≤line72 f r o := nonneg (fun _ => h _)

theorem counts (P : Paint) (r : Bool) (x : Square) :
    groups (surplus P (axis r)) r x =
    3*line72 (A P (axis r)) r x + 2*line72 (U P (axis r)) r x - 72 := by
  unfold surplus
  have k : groups (fun i => span (score P (axis r)) (axis r) i-6) r x =
      groups (span (score P (axis r)) (axis r)) r x - 72 :=
    minus _ _ _ _
  rw [k,←lineDecomp]
  unfold score
  rw [acrossAdd,acrossTimes,acrossTimes]

theorem grouped (h : valid P) (r : Bool) (o : Square) :
    0≤groups (surplus P (axis r)) r o := nonneg (fun _ => h _ _)

theorem lengthCap (P : Paint) (r : Bool) (o : Square) :
    3*line72 (A P (axis r)) r o ≤ 72+groups (surplus P (axis r)) r o := by
  rw [counts]
  have := acrossPos r o (f:=U P (axis r)) (fun _ => (markLim _).1)
  omega

theorem noPrimary (h : valid P) (w : line72 (A P (axis r)) r o=0) :
    36≤line72 (F P) r o := by
  have t := grouped h r o
  rw [counts,w] at t
  have := acrossLe r o (f:=U P (axis r)) (g:=F P) (fun x => (small P _ x).2.2.2.2.2.2)
  omega

noncomputable def othersCost (P : Paint) (r : Bool) (o : Square) :=
  let g := fun j => groups (surplus P (axis r)) r (walk o (other r) j)
  g (-2)+g (-1)+g 1+g 2+g 3

theorem sideCounts (h : valid P) (w : line72 (A P (axis r)) r o=0) :
    3*band (A P (axis r)) r o ≤ 360+othersCost P r o := by
  have k (i) := lengthCap P r (walk o (other r) i)
  have := k (-2)
  have := k (-1)
  have := k 1
  have := k 2
  have := k 3
  have _ := h (axis r) o
  simp only [band,row,six,othersCost,show (0:Int)-2= -2 by decide,
    show (1:Int)-2= -1 by decide,show (2:Int)-2=0 by decide,
    show (3:Int)-2=1 by decide,show (4:Int)-2=2 by decide,show (5:Int)-2=3 by decide,stay]
  omega

theorem sidesNonneg (h : valid P) (r : Bool) (o : Square) : 0≤othersCost P r o := by
  have k (i) := grouped h r (walk o (other r) i)
  have := k (-2)
  have := k (-1)
  have := k 1
  have := k 2
  have := k 3
  unfold othersCost
  dsimp;omega

#print axioms noPrimary
#print axioms sideCounts
end Threats.Density.Strict

