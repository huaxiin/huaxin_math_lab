import NoTight
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {R : Square → Prop} {d : Dir} {x : Square}

noncomputable def swing (R : Square → Prop) (d : Dir) (x : Square) :=
  leftGap R d x + 2*behind R d x - ahead R d x

noncomputable def balance (R : Square → Prop) (d : Dir) (x : Square) : Int := by
  classical
  exact if R x then swing R d x else
    swing R d (walk x d (ahead R d x)) - 4*ahead R d x

noncomputable def extra (R : Square → Prop) (d : Dir) (x : Square) : Int := by
  classical
  exact if R x then 12-leftGap R d x-behind R d x-ahead R d x-rightGap R d x else 0

theorem stepBalance (u : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    balance R d (walk x d 1) =
      swing R d (walk x d (ahead R d x)) - 4*ahead R d x + 4 := by
  obtain ⟨l,_,m,y⟩ := forth u v x
  unfold balance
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

theorem swingLim (u : Closed (loss lines) I) (v : loadable I R d) (h : R x) :
    4*behind R d x-10≤swing R d x ∧ swing R d x≤10 := by
  have b := checkFour u v h
  unfold valid at b
  unfold swing
  omega

theorem balanceLim (u : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    -6≤balance R d x ∧ balance R d x≤10 := by
  unfold balance
  split
  · rename_i h
    have := swingLim u v h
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
  have := swingLim u v p
  omega

theorem extraLim (u : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    0≤extra R d x ∧ extra R d x=12*flag (R x)-4 + delta d (balance R d) x := by
  unfold delta
  rw [stepBalance u v]
  by_cases h : R x
  · rw [markOn h]
    unfold balance extra
    rw [ite_eq_left h,ite_eq_left h]
    unfold swing
    obtain ⟨a,b,c⟩ := shift u v h
    rw [a,b,c]
    have k := checkFour u v h
    unfold valid at k
    omega
  rw [markOff h]
  unfold balance extra
  rw [ite_eq_right h,ite_eq_right h]
  omega

theorem extraZero (u : Closed (loss lines) I) (v : loadable I R d) (w : R x)
    (h : extra R d x=0) (r : Bool) (i j : Int)
    (a : 1≤i) (b : i≤5) (c : 1≤j) (e : j≤5)
    (f : R (pos ⟨x,d,r⟩ i)) (g : R (pos ⟨x,d,r⟩ j)) : i=j := by
  unfold extra at h
  rw [ite_eq_left w] at h
  have k := checkFour u v w
  unfold valid at k
  cases r
  · have := clearGap u v x i f
    have := clearGap u v x j g
    omega
  have := clearGap u v x (-i) f
  have := clearGap u v x (-j) g
  omega

#print axioms balanceLim
#print axioms extraLim
#print axioms extraZero
end Threats.Density

