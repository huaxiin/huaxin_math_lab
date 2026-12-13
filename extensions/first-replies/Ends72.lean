import Cross72
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}


noncomputable def lo (P : Paint) (d : Dir) (x : Square) :=
  flag (countA P d x=1 ∧ A P d x=1)
noncomputable def hi (P : Paint) (d : Dir) (x : Square) :=
  flag (countA P d x=1 ∧ A P d (walk x d 5)=1)

theorem endsLe (h : valid P) (d : Dir) (x : Square) :
    lo P d x+hi P d x≤surplus P d x := by
  have := localFacts h d x
  by_cases a : countA P d x=1
  · have b : A P d x+A P d (walk x d 5) ≤ countA P d x := by
      have := (small P d (walk x d 1)).1
      have := (small P d (walk x d 2)).1
      have := (small P d (walk x d 3)).1
      have := (small P d (walk x d 4)).1
      simp only [countA,span,six,stay];omega
    have := (small P d x).1
    have := (small P d (walk x d 5)).1
    unfold lo hi flag
    split <;> split <;> omega
  have t := h d x
  simp [lo,hi,flag,a,t]

theorem shiftCount (P : Paint) (d : Dir) (x : Square) :
    countA P d (walk x d 1)+A P d x=countA P d x+A P d (walk x d 6) := by
  simp [countA,span,six]
  omega

theorem toLeft {x : Square} (a : countA P d (walk x d 1)=0) (b : lo P d x=0) :
    countA P d x=0 := by
  have := shiftCount P d x
  have := (small P d x).2.1
  have := (small P d (walk x d 6)).1
  have t : 0≤countA P d x := (spanLim _ (k:=1) (fun _ => markLim _) _ _).1
  unfold lo flag at b
  split at b <;> omega

theorem toRight {x : Square} (a : countA P d x=0) (b : hi P d (walk x d 1)=0) :
    countA P d (walk x d 1)=0 := by
  have := shiftCount P d x
  have := (small P d x).1
  have := (small P d (walk x d 6)).2.1
  have t : 0≤countA P d (walk x d 1) := (spanLim _ (k:=1) (fun _ => markLim _) _ _).1
  unfold hi flag at b
  rw [addWalk,show (1:Int)+5=6 by decide] at b
  split at b <;> omega

def slide33 (f : Map) (d : Dir) (a : Int) (x : Square) :=
  series a (fun i => f (walk x d i)) 33

noncomputable def exits (P : Paint) (d : Dir) (x : Square) :=
  slide33 (lo P d) d 0 x+slide33 (hi P d) d 34 x

theorem exitsPos (P : Paint) (d : Dir) (x : Square) : 0≤exits P d x :=
  Int.add_nonneg (nonneg (fun _ => (markLim _).1)) (nonneg (fun _ => (markLim _).1))

theorem extend (p : countA P d (walk o d 33)=0) (q : exits P d o=0)
    (i : Int) (l : 0≤i) (u : i≤66) : countA P d (walk o d i)=0 := by
  have a : 0≤slide33 (lo P d) d 0 o := nonneg (fun _ => (markLim _).1)
  have b : 0≤slide33 (hi P d) d 34 o := nonneg (fun _ => (markLim _).1)
  unfold exits at q
  have E (j : Int) (m : 0≤j) (n : j<33) : lo P d (walk o d j)=0 := by
    have h : lo P d (walk o d j)≤slide33 (lo P d) d 0 o :=
      member (f:=fun i => lo P d (walk o d i)) (fun _ => (markLim _).1) m (by omega)
    have t : 0≤lo P d (walk o d j) := (markLim _).1
    omega
  have F (j : Int) (m : 34≤j) (n : j≤66) : hi P d (walk o d j)=0 := by
    have h : hi P d (walk o d j)≤slide33 (hi P d) d 34 o :=
      member (f:=fun i => hi P d (walk o d i)) (fun _ => (markLim _).1) m (by omega)
    have t : 0≤hi P d (walk o d j) := (markLim _).1
    omega
  have near (k : Nat) (m : k≤33) :
      countA P d (walk o d (33-k))=0 ∧ countA P d (walk o d (33+k))=0 := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      obtain ⟨g,h⟩ := ih (by omega)
      constructor
      · apply toLeft _ (E _ (by omega) (by omega))
        rw [addWalk,show 33-((k+1:Nat):Int)+1=33-k by omega]
        exact g
      have y : walk o d (33+((k+1:Nat):Int))=walk (walk o d (33+k)) d 1 := by
        rw [addWalk];congr 1
      rw [y]
      exact toRight h (by rw [←y];apply F <;> omega)
  by_cases s : i≤33
  · have := (near (33-i).toNat (by omega)).1
    rwa [show 33-((33-i).toNat:Int)=i by omega] at this
  have := (near (i-33).toNat (by omega)).2
  rwa [show 33+((i-33).toNat:Int)=i by omega] at this

theorem fullLine (p : countA P (axis r) (walk o (axis r) 33)=0)
    (q : exits P (axis r) o=0) : line72 (A P (axis r)) r o=0 := by
  rw [lineDecomp]
  have h : groups (span (A P (axis r)) (axis r)) r o=series 0 (fun _ => 0) 12 := by
    apply uptoEq
    intro t l u
    exact extend p q (6*t) (by omega) (by omega)
  rw [h,sumConst,Int.zero_mul]

theorem transversalBound (h : valid P) (r : Bool) (o : Square) :
    18*unmarked P (axis r) (walk o (axis r) 33) ≤
      18*exits P (axis r) o + othersCost P r o + 3*line72 (arms P r) r o := by
  have a : 0≤line72 (arms P r) r o :=
    acrossPos _ _ (fun i => Int.add_nonneg (Int.add_nonneg
      (h _ (transversal _ _ i)) (h _ (transversal _ _ i))) (h _ (transversal _ _ i)))
  have b := sidesNonneg h r o
  have := exitsPos P (axis r) o
  unfold unmarked
  by_cases c : countA P (axis r) (walk o (axis r) 33)=0
  · rw [markOn c]
    by_cases q : exits P (axis r) o=0
    · have := crossCost h (fullLine c q);omega
    omega
  rw [markOff c];omega

#print axioms transversalBound
#print axioms endsLe
#print axioms extend
end Threats.Density.Strict

