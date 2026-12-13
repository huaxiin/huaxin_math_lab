import Gaps
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {R : Square → Prop} {d : Dir} {x : Square}

def valid (a b c e : Int) :=
  1≤a ∧ 1≤b ∧ 1≤c ∧ 1≤e ∧ a+b≤6 ∧ b+c≤6 ∧ c+e≤6 ∧ (a+b+c≤7 ∨ b+c+e≤7)

theorem clearGap (u : Closed (loss lines) I) (v : loadable I R d)
    (x : Square) (i : Int) (k : R (walk x d i)) :
    let a := leftGap R d x
    let b := behind R d x
    let c := ahead R d x
    let e := rightGap R d x
    i≤ -a-b ∨ i= -b ∨ i=0 ∨ i=c ∨ c+e≤i := by
  intro a b c e
  by_cases p : i=0
  · exact .inr (.inr (.inl p))
  by_cases t : i<0
  · have z : b≤ -i := (back u v x).2.2.2 (-i) (by omega) (by simpa using k)
    by_cases h : i= -b
    · exact .inr (.inl h)
    have f : a≤ -i-b := (back u v (walk x d (-b))).2.2.2 (-i-b)
      (by omega) (by rw [addWalk,show -b+ -(-i-b)=i by omega];exact k)
    exact .inl (by omega)
  have z : c≤i := (forth u v x).2.2.2 i (by omega) k
  by_cases h : i=c
  · exact .inr (.inr (.inr (.inl h)))
  have f : e≤i-c := (forth u v (walk x d c)).2.2.2 (i-c)
    (by omega) (by rw [addWalk,show c+(i-c)=i by omega];exact k)
  exact .inr (.inr (.inr (.inr (by omega))))

theorem checkFour (u : Closed (loss lines) I) (v : loadable I R d) (w : R x) :
    valid (leftGap R d x) (behind R d x) (ahead R d x) (rightGap R d x) := by
  let a := leftGap R d x
  let b := behind R d x
  let c := ahead R d x
  let e := rightGap R d x
  have ap : 1≤a := (back u v (walk x d (-b))).1
  have bp : 1≤b := (back u v x).1
  have cp : 1≤c := (forth u v x).1
  have ep : 1≤e := (forth u v (walk x d c)).1
  have ce : c+e≤6 := sumRight u v x
  have bc : b+c≤6 := by
    obtain ⟨i,j,l,r,y,z,n,h,k⟩ := freshSix u v (walk x d (1-b))
    rw [addWalk] at h k
    have := clearGap u v _ _ h
    have := clearGap u v _ _ k
    omega
  have ab : a+b≤6 := by
    obtain ⟨i,j,l,r,y,z,n,h,k⟩ := freshSix u v (walk x d (-6))
    rw [addWalk] at h k
    have := clearGap u v _ _ h
    have := clearGap u v _ _ k
    omega
  refine ⟨ap,bp,cp,ep,ab,bc,ce,?_⟩
  apply Classical.byContradiction
  intro q
  refine forcedSplit u v w (1-a-b) (1-b) (-b) c (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega)
      (back u v x).2.2.1 (forth u v x).2.2.1
  · intro i l k t
    have := clearGap u v _ _ t
    omega
  intro i l k t
  have := clearGap u v _ _ t
  omega

#print axioms clearGap
#print axioms checkFour
end Threats.Density

