import GapPrice
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {R : Square → Prop} {d : Dir} {x : Square}

noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0

theorem markOn {P : Prop} (h : P) : flag P=1 := by simp [flag,h]
theorem markOff {P : Prop} (h : ¬P) : flag P=0 := by simp [flag,h]
theorem markLim (P : Prop) : 0≤flag P ∧ flag P≤1 := by
  unfold flag
  split <;> omega

noncomputable def center (s : Bool) (R : Square → Prop) (d : Dir) (x : Square) :=
  price s (leftGap R d x) (behind R d x) (ahead R d x)

noncomputable def value (s : Bool) (R : Square → Prop) (d : Dir) (x : Square) : Int := by
  classical
  exact if R x then center s R d x else
    center s R d (walk x d (ahead R d x)) - 2*ahead R d x

noncomputable def cost (s : Bool) (R : Square → Prop) (d : Dir) (x : Square) : Int := by
  classical
  exact if R x then
    charge s (leftGap R d x) (behind R d x) (ahead R d x) (rightGap R d x) else 0

theorem plusOne (u : Closed (loss lines) I) (v : loadable I R d) (s : Bool) (x : Square) :
    value s R d (walk x d 1) =
      center s R d (walk x d (ahead R d x)) - 2*ahead R d x + 2 := by
  obtain ⟨l,_,m,y⟩ := forth u v x
  unfold value
  split
  · rename_i h
    have := y 1 (by decide) h
    rw [show ahead R d x=1 by omega]
    omega
  rename_i h
  have n : ahead R d x≠1 := fun e => h (e ▸ m)
  obtain ⟨k,_,a,b⟩ := forth u v (walk x d 1)
  rw [addWalk] at a
  have p := y _ (by omega) a
  have r := b (ahead R d x-1) (by omega)
    (by rw [addWalk,show 1+(ahead R d x-1)=ahead R d x by omega];exact m)
  rw [addWalk,show 1+ahead R d (walk x d 1)=ahead R d x by omega]
  omega

theorem centerLim (u : Closed (loss lines) I) (v : loadable I R d) (s : Bool) (h : R x) :
    2*behind R d x-2≤center s R d x ∧ center s R d x≤8 := by
  have b := priceOK s (checkFour u v h)
  exact ⟨b.1,b.2.1⟩

theorem valueLim (u : Closed (loss lines) I) (v : loadable I R d) (s : Bool) (x : Square) :
    0≤value s R d x ∧ value s R d x≤8 := by
  unfold value
  split
  · rename_i h
    have := centerLim u v s h
    have := (back u v x).1
    omega
  rename_i k
  let y := walk x d (ahead R d x)
  obtain ⟨l,_,p,q⟩ := forth u v x
  obtain ⟨m,_,w,_⟩ := back u v y
  change R (walk (walk x d (ahead R d x)) d (-(behind R d y))) at w
  rw [addWalk] at w
  have lo : ahead R d x < behind R d y := by
    by_cases r : ahead R d x=behind R d y
    · exact False.elim (k (by rwa [show ahead R d x+ -(behind R d y)=0 by omega,stay] at w))
    by_cases h : ahead R d x < behind R d y
    · exact h
    have := q _ (by omega) w
    omega
  unfold y at lo
  have := centerLim u v s p
  omega

theorem localCost (u : Closed (loss lines) I) (v : loadable I R d) (s : Bool) (x : Square) :
    cost s R d x ≤ 6*flag (R x)-2 + value s R d (walk x d 1) - value s R d x := by
  rw [plusOne u v]
  by_cases h : R x
  · rw [markOn h]
    unfold value cost
    rw [ite_eq_left h,ite_eq_left h]
    unfold center
    obtain ⟨a,b,c⟩ := shift u v h
    rw [a,b,c]
    have := (priceOK s (checkFour u v h)).2.2
    omega
  rw [markOff h]
  unfold value cost
  rw [ite_eq_right h,ite_eq_right h]
  omega

#print axioms valueLim
#print axioms localCost
end Threats.Density

