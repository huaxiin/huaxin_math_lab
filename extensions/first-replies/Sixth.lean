import Widen
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {i j : Int}
variable {W : Player X S} {s r : X} {n : Nat}

noncomputable def rank (W : Player X S) (s : X) (x : Square) :=
  flag (live W s .hori x)+flag (live W s .vert x)+flag (live W s .up x)+flag (live W s .down x)

def inside (a b : Int) (m n : Nat) (x : Square) :=
  a≤x.1 ∧ x.1<a+m ∧ b≤x.2 ∧ x.2<b+n

theorem restrictSum (a b : Int) (m n : Nat) (f g : Square → Int)
    (w : ∀ x, inside a b m n x → f x≤g x) :
    area a b m n f ≤ area a b m n g := by
  let z := fun (x : Square) => if a≤x.1 ∧ x.1<a+m ∧ b≤x.2 ∧ x.2<b+n then g x else f x
  have k (x) : f x≤z x := by unfold z;split;exact w _ (by assumption);omega
  have h : area a b m n z=area a b m n g := by
    unfold area
    apply sumAgree
    intro i l u
    apply sumAgree
    intro j r t
    simp [z,l,u,r,t]
  rw [←h]
  exact boxMono _ _ _ _ k

set_option maxHeartbeats 1400000 in
theorem allowance (W : Player X S) (s : X) (a b : Int) (m n : Nat)
    (f : Square → Int)
    (c : ∀ x, inside a b m n x → clear W s x)
    (k : ∀ x, inside a b m n x → 2*rank W s x≤2+f x) :
    (m:Int)*n ≤ area a b m n f+12*((m:Int)+n) := by
  have u (x : Square) (t : inside a b m n x) : 1≤f x + delta .hori (V W s .hori) x +
      delta .vert (V W s .vert) x + delta .up (V W s .up) x + delta .down (V W s .down) x := by
    have l (d) : 1≤tax W s d x+delta d (V W s d) x := by
      have := (step W s d x).2
      rwa [full,ite_eq_left (c x t)] at this
    have z : ¬manyWays (firstIn W s) x := by
      rintro ⟨d,e,v,p,q⟩
      exact v (single p q)
    have y := capacity (firstIn W s) x
    rw [markOff z] at y
    have := l .hori
    have := l .vert
    have := l .up
    have := l .down
    have q := k x t
    unfold rank at q
    unfold tax at *
    omega
  have w := restrictSum a b m n (fun _ => 1) _ u
  rw [boxConst] at w
  simp only [boxAdd] at w
  have lim (d : Dir) (x) : -4≤V W s d x ∧ V W s d x≤0 := (step W s d x).1
  have := Density.horizontal a b m n _ (lim .hori)
  have := Density.vertical a b m n _ (lim .vert)
  have := rising a b m n _ (lim .up)
  have := falling a b m n _ (lim .down)
  omega

theorem responseBound (W : Player X S) (s : X) (a b : Int) (m n : Nat)
    (t : Int)
    (c : ∀ x, inside a b m n x → clear W s x)
    (k : ∀ x, inside a b m n x → rank W s x≤t) :
    (m:Int)*n ≤ (2*t-2)*area a b m n (fun x => flag (responsive W s x))+12*((m:Int)+n) := by
  rw [←boxScale]
  apply allowance W s a b m n _ c
  intro x y
  by_cases u : responsive W s x
  · rw [markOn u,Int.mul_one]; have := k x y;omega
  have v := capacity (live W s) x
  change ¬manyWays (live W s) x at u
  rw [markOff u] at v
  unfold responsive
  rw [markOff u,Int.mul_zero]
  unfold rank;omega

theorem ceiling (W : Player X S) (s : X) (x : Square) : rank W s x≤4 := by
  have := markLim (live W s .hori x)
  have := markLim (live W s .vert x)
  have := markLim (live W s .up x)
  have := markLim (live W s .down x)
  unfold rank;omega

theorem sixth (W : Player X S) (s : X) (a b : Int) (m n : Nat)
    (c : ∀ x, inside a b m n x → clear W s x) :
    (m:Int)*n ≤ 6*area a b m n (fun x => flag (responsive W s x))+12*((m:Int)+n) :=
  responseBound W s a b m n 4 c (fun x _ => ceiling _ _ x)

theorem half (W : Player X S) (s : X) (a b : Int) (m n : Nat)
    (c : ∀ x, inside a b m n x → clear W s x)
    (k : ∀ x, inside a b m n x → rank W s x≤2) :
    (m:Int)*n ≤ 2*area a b m n (fun x => flag (responsive W s x))+12*((m:Int)+n) :=
  responseBound W s a b m n 2 c k

theorem planeSixth (W : Player X (fun _ => True)) (s : X)
    (e : W.board s=(fun _ => free)) (a b : Int) (m n : Nat) :
    (m:Int)*n ≤ 6*area a b m n (fun x => flag (responsive W s x))+12*((m:Int)+n) := by
  apply sixth
  intro x _ d i _ _
  rw [e]
  exact ⟨trivial,rfl⟩

#print axioms allowance
#print axioms sixth
#print axioms half
#print axioms planeSixth
end Threats.Test

