import Lead
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {i j : Int}
variable {W : Player X S} {s r : X} {n : Nat}

theorem found (h : frame S o d) (e : empty8 (W.board s) o d)
    (a : 0≤i) (b : i≤5) :
    ∃ j : Int, 0≤j ∧ j≤5 ∧ j≠i ∧ live W s d (walk o d j) := by
  let j := if i=0 then (1:Int) else 0
  have y : 0≤j ∧ j≤5 ∧ j≠i := by unfold j;split <;> omega
  rcases lead h e a b y.1 y.2.1 y.2.2 with g|⟨k,l,m,n,_,v⟩
  · exact ⟨_,y.1,y.2.1,y.2.2,.inl g⟩
  exact ⟨_,l,m,n,.inr v⟩

def six (f : Int → Int) := f 0+f 1+f 2+f 3+f 4+f 5
def pulse (i c t : Int) := if t=i then c else 0

theorem mark {a : Int} (f : Int → Int) (u : ∀ t, 0≤t → t≤5 → 0≤f t)
    (m : 0≤i) (n : i≤5) (v : a≤f i) :
    a≤six f := by
  have := u 0 (by decide) (by decide)
  have := u 1 (by decide) (by decide)
  have := u 2 (by decide) (by decide)
  have := u 3 (by decide) (by decide)
  have := u 4 (by decide) (by decide)
  have := u 5 (by decide) (by decide)
  unfold six
  have r : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem debit (f : Int → Int) (a : Int) (l : 0≤i) (u : i≤5) :
    six (fun t => f t-pulse i a t)=six f-a := by
  have r : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [six,pulse] <;> omega

theorem twoMarks {a b : Int} (f : Int → Int) (u : ∀ t, 0≤t → t≤5 → 0≤f t)
    (l : 0≤i) (k : i≤5) (m : 0≤j) (n : j≤5) (t : i≠j)
    (v : a≤f i) (w : b≤f j) : a+b≤six f := by
  let g := fun x => f x-pulse i a x
  have r (x) (y : 0≤x) (z : x≤5) : 0≤g x := by
    have := u x y z
    unfold g pulse;split <;> subst_vars <;> omega
  have e : b≤g j := by simp [g,pulse,Ne.symm t,w]
  have d := mark g r m n e
  unfold g at d; rw [debit _ _ l k] at d;omega

theorem threeMarks {q : Int} (f : Int → Int) (u : ∀ t, 0≤t → t≤5 → 0≤f t)
    (l : 0≤i) (k : i≤5) (m : 0≤j) (n : j≤5) (t : i≠j) (p : 0≤q) (s' : q≤5)
    (b : q≠i) (c : q≠j) (v : 2≤f i) (w : 2≤f j) (z : 2≤f q) : 6≤six f := by
  let g := fun x => f x-pulse q 2 x
  have r (x) (y : 0≤x) (a : x≤5) : 0≤g x := by
    have := u x y a
    unfold g pulse;split <;> subst_vars <;> omega
  have e : 2≤g i := by simp [g,pulse,Ne.symm b,v]
  have e' : 2≤g j := by simp [g,pulse,Ne.symm c,w]
  have h := twoMarks g r l k m n t e e'
  unfold g at h; rw [debit _ _ p s'] at h;omega

noncomputable def tax (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  2*flag (live W s d x) + flag (firstIn W s d x)

theorem limits (W : Player X S) (s : X) (d : Dir) (x : Square) :
    0≤tax W s d x ∧ tax W s d x≤3 := by
  have := markLim (live W s d x)
  have := markLim (firstIn W s d x)
  unfold tax;omega

theorem total (h : frame S o d) (e : empty8 (W.board s) o d) :
    6≤six (fun i => tax W s d (walk o d i)) := by
  let f := fun i => tax W s d (walk o d i)
  have g (t) (_ : 0≤t) (_ : t≤5) : 0≤f t := (limits _ _ _ _).1
  have p (t) (u : live W s d (walk o d t)) : 2≤f t := by
    have := markLim (firstIn W s d (walk o d t))
    unfold f tax;rw [markOn u];omega
  obtain ⟨i,l,k,_,q⟩ := found h e (i:=0) (by decide) (by decide)
  obtain ⟨j,m,n,b,w⟩ := found h e l k
  rcases lead h e l k m n b with t|⟨a,y,z,u,v,c⟩
  · rcases lead h e m n l k (Ne.symm b) with r|⟨a,y,z,u,v,c⟩
    · have q' : 3≤f i := by unfold f tax;rw [markOn q,markOn r];decide
      have w' : 3≤f j := by unfold f tax;rw [markOn w,markOn t];decide
      exact twoMarks f g l k m n (Ne.symm b) q' w'
    exact threeMarks f g l k m n (Ne.symm b) y z v u (p _ q) (p _ w) (p _ (.inr c))
  exact threeMarks f g l k m n (Ne.symm b) y z u v (p _ q) (p _ w) (p _ (.inr c))

#print axioms total
end Threats.Test

