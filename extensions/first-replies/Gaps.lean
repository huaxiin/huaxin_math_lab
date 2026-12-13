import Restricted
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {R : Square → Prop} {d : Dir} {x : Square}

/-- The first eligible point among the next five. -/
noncomputable def closest (P : Int → Prop) : Int := by
  classical
  exact if P 1 then 1 else if P 2 then 2 else if P 3 then 3 else if P 4 then 4 else 5

theorem spec (P : Int → Prop) (e : ∃ i, 1≤i ∧ i≤5 ∧ P i) :
    1≤closest P ∧ closest P≤5 ∧ P (closest P) ∧ ∀ i, 1≤i → P i → closest P ≤ i := by
  obtain ⟨i,l,h,t⟩ := e
  unfold closest
  split
  · rename_i h1
    exact ⟨by decide,by decide,h1,fun _ a _ => a⟩
  rename_i h1
  split
  · rename_i h2
    exact ⟨by decide,by decide,h2,fun j a p => by
      have : j≠1 := fun e => h1 (e ▸ p)
      omega⟩
  rename_i h2
  split
  · rename_i h3
    exact ⟨by decide,by decide,h3,fun j a p => by
      have : j≠1 := fun e => h1 (e ▸ p)
      have : j≠2 := fun e => h2 (e ▸ p)
      omega⟩
  rename_i h3
  split
  · rename_i h4
    exact ⟨by decide,by decide,h4,fun j a p => by
      have : j≠1 := fun e => h1 (e ▸ p)
      have : j≠2 := fun e => h2 (e ▸ p)
      have : j≠3 := fun e => h3 (e ▸ p)
      omega⟩
  rename_i h4
  have k (j : Int) (a : 1≤j) (p : P j) : 5≤j := by
    have : j≠1 := fun e => h1 (e ▸ p)
    have : j≠2 := fun e => h2 (e ▸ p)
    have : j≠3 := fun e => h3 (e ▸ p)
    have : j≠4 := fun e => h4 (e ▸ p)
    omega
  have := k i l t
  have m : i=5 := by omega
  exact ⟨by decide,by decide,m ▸ t,k⟩

noncomputable def ahead (R : Square → Prop) (d : Dir) (x : Square) :=
  closest (fun i => R (walk x d i))
noncomputable def behind (R : Square → Prop) (d : Dir) (x : Square) :=
  closest (fun i => R (walk x d (-i)))
noncomputable def leftGap (R : Square → Prop) (d : Dir) (x : Square) :=
  behind R d (walk x d (-(behind R d x)))
noncomputable def rightGap (R : Square → Prop) (d : Dir) (x : Square) :=
  ahead R d (walk x d (ahead R d x))

theorem forth (u : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    1≤ahead R d x ∧ ahead R d x≤5 ∧ R (walk x d (ahead R d x)) ∧
    ∀ i, 1≤i → R (walk x d i) → ahead R d x≤i := by
  apply spec (fun i => R (walk x d i))
  obtain ⟨i,j,l,w,y,b,n,a,t⟩ := freshSix u v x
  by_cases p : i=0
  · exact ⟨j,by omega,b,t⟩
  exact ⟨i,by omega,w,a⟩

theorem back (u : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    1≤behind R d x ∧ behind R d x≤5 ∧ R (walk x d (-(behind R d x))) ∧
    ∀ i, 1≤i → R (walk x d (-i)) → behind R d x≤i := by
  apply spec (fun i => R (walk x d (-i)))
  obtain ⟨i,j,l,w,y,b,n,a,t⟩ := freshSix u v (walk x d (-5))
  by_cases p : i=5
  · refine ⟨5-j,by omega,by omega,?_⟩
    rw [addWalk] at t
    exact (show -5+j= -(5-j) by omega) ▸ t
  refine ⟨5-i,by omega,by omega,?_⟩
  rw [addWalk] at a
  exact (show -5+i= -(5-i) by omega) ▸ a

theorem shift (u : Closed (loss lines) I) (v : loadable I R d) (w : R x) :
    let y := walk x d (ahead R d x)
    leftGap R d y=behind R d x ∧ behind R d y=ahead R d x ∧ ahead R d y=rightGap R d x := by
  intro y
  obtain ⟨l,_,_,f⟩ := forth u v x
  obtain ⟨k,_,t,b⟩ := back u v y
  have k0 : ahead R d x+ -(ahead R d x)=0 := by omega
  have h := b (ahead R d x) l (by simpa [y,k0] using w)
  have p : behind R d y=ahead R d x := by
    by_cases e : behind R d y=ahead R d x
    · exact e
    have := f (ahead R d x + -(behind R d y)) (by omega) (by simpa [y] using t)
    omega
  exact ⟨by simp [leftGap,p,y,k0],p,rfl⟩

theorem sumRight (u : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    ahead R d x + rightGap R d x ≤6 := by
  obtain ⟨i,j,a,b,c,e,n,t,z⟩ := freshSix u v (walk x d 1)
  rw [addWalk] at t z
  have f := (forth u v x).2.2.2
  have k := f _ (by omega) t
  have h := f _ (by omega) z
  have sub (m : Int) (s : ahead R d x < m) (p : R (walk x d m)) :
      ahead R d x+rightGap R d x ≤ m := by
    have w := (forth u v (walk x d (ahead R d x))).2.2.2 (m-ahead R d x)
      (by omega) (by rw [addWalk,show ahead R d x+(m-ahead R d x)=m by omega];exact p)
    unfold rightGap
    omega
  by_cases y : i<j
  · have := sub _ (by omega) z
    omega
  have := sub _ (by omega) t
  omega

#print axioms shift
#print axioms sumRight
end Threats.Density

