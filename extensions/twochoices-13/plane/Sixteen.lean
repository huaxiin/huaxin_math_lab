import Aligned
import Lattice
import Bound16
namespace Flex.Grid
open Board
namespace Patch
variable {r : Nat} {P : Patch r}
theorem pop (x : Nat) (s : List Nat) (n : s.Nodup) (h : x∈s) :
    total s (fun c => if x=c then 1 else 0) = 1 := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    rw [t1]
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp h with e|m
    · subst y
      have w (z) (q : z∈s) : (if x=z then 1 else 0)=0 :=
        ite_eq_right (fun f : x=z => a (f.symm ▸ q))
      rw [zeros _ _ w];simp
    have v : x≠y := fun e => a (e ▸ m)
    simp [v,ih b m]

theorem partition (P : Patch r) (h : 0<r) :
    total (List.range r) (fun c => (P.group c).length) = P.E.length := by
  unfold group
  generalize P.E = s
  induction s with
  | nil => exact zeros _ _ (fun _ _ => rfl)
  | cons k s ih =>
    have f : P.classOf k ∈ List.range r := List.mem_range.mpr (Nat.mod_lt _ h)
    have g := pop _ _ List.nodup_range f
    have e (c : Nat) :
        ((k::s).filter (fun i => decide (P.classOf i = c))).length =
        (if P.classOf k=c then 1 else 0) +
          (s.filter (fun i => decide (P.classOf i = c))).length := by
      by_cases t : P.classOf k = c <;> simp [t,Nat.add_comm]
    simp only [e,List.length_cons]
    rw [join,g,ih,Nat.add_comm]

theorem onePhase (A : P.Protect) (c : Nat) : 8*(P.group c).length ≤ 5*P.V.length := by
  have e := planeBound (play A c) (grid4 A c)
  change 16*(P.group c).length ≤ 10*P.V.length at e
  omega

theorem groups (A : P.Protect) (h : 0<r) : 8*P.E.length ≤ r*(5*P.V.length) := by
  have t (s : List Nat) :
      8*total s (fun c => (P.group c).length) ≤ s.length*(5*P.V.length) := by
    induction s with
    | nil => simp
    | cons c s ih =>
      rw [t1,List.length_cons,Nat.add_mul,Nat.one_mul]
      have f := onePhase A c
      omega
  have u := t (List.range r)
  rw [partition _ h,List.length_range] at u
  exact u

theorem sixteen {Q : Patch 6} (A : Q.Protect) :
    4*Q.E.length ≤ 15*Q.V.length := by
  have t := groups A (by decide)
  omega

/-- b black moves in the test box, t actual answers there. Each white stone
    can remove at most 28 sevens. The still open windows are cut down to
    the remaining free points. -/
theorem adaptive {Q : Patch 6} (A : Q.Protect) {N W b t : Nat}
    (answers : t≤b) (free : Q.V.length+b+t≤N)
    (alive : W≤Q.E.length+28*t) : 4*W ≤ 15*N+82*b := by
  have s := sixteen A
  omega

theorem large {Q : Patch 6} (A : Q.Protect) {h w : Nat}
    (size : Q.V.length=h*w)
    (all : Q.E.length + 18*(h+w) = 4*(h*w)+72) :
    h*w+288 ≤ 72*(h+w) := by
  have s := sixteen A
  omega

end Patch

variable {w h : Nat} {s : List Window}
theorem alignedCount (D : Defence w h) (n : s.Nodup)
    (g : ∀ z∈s, real w h z ∧ z.phase 6=0) : 8*s.length ≤ 5*(w*h) := by
  have t := Patch.onePhase (sample D n (fun z u => (g z u).1)) 0
  have e : (make w h s n).group 0 = List.range s.length := by
    apply List.filter_eq_self.mpr
    intro k u
    apply decide_eq_true
    exact (g _ (atMem u)).2
  rw [e,List.length_range] at t
  change 8*s.length ≤ 5*(box w h).length at t
  rwa [boxSize] at t

variable {m n : Nat}
theorem test (D : Defence (width m) (width n)) :
    8*(m*width n + width m*n + (width m-6)*n + (width m-6)*n) ≤
      5*(width m*width n) := by
  have t := alignedCount D (alignedNd m n) (by
    intro z r
    simp only [aligned,List.mem_append] at r
    rcases r with ((a|a)|a)|a <;> exact inStripe a)
  simpa [aligned,stripe,zone,Nat.add_assoc] using t

theorem no13 {w h} (u : 631≤w) (v : 13≤h) (D : Defence w h) : False := by
  have a : width 105≤w := u
  have b : width 2≤h := v
  exact (by decide : ¬8*(105*width 2 + width 105*2 + (width 105-6)*2 +
    (width 105-6)*2) ≤ 5*(width 105*width 2)) (test (restrict D a b))

theorem no67 {w h} (u : 67≤w) (v : 67≤h) (D : Defence w h) : False := by
  have a : width 11≤w := u
  have b : width 11≤h := v
  exact (by decide : ¬8*(11*width 11 + width 11*11 + (width 11-6)*11 +
    (width 11-6)*11) ≤ 5*(width 11*width 11)) (test (restrict D a b))

#print axioms Patch.sixteen
#print axioms Patch.adaptive
#print axioms test
#print axioms no13
#print axioms no67
end Flex.Grid
