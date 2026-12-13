import Footprint
noncomputable section
open Classical
namespace Flex.Grid.Patch
open Board
universe u
variable {S : Type u} {P : Patch 6} {x y : Pt} {s t : S} {k : Nat}

/-- The state may contain the entire play, including a virtual game elsewhere.
    y=x means a pass in the test box. The displayed properties are required
    only on reachable states (take S to consist of such states). -/
structure Plan (P : Patch 6) (S : Type u) where
  B : S → SetOf Pt
  W : S → SetOf Pt
  reply : S → Pt → Pt
  next : S → Pt → S
  safe : ∀ s, ∀ k∈P.E, P.openAt k (W s) → ∃ x, P.line k x ∧ ¬B s x
  legal : ∀ s x, P.free (B s) (W s) x →
    P.free (B s) (W s) (reply s x) ∧ B (next s x) = played (B s) x ∧
      W (next s x) = added (W s) x (reply s x)

namespace Plan
variable (A : P.Plan S)
def avail (s : S) := P.free (A.B s) (A.W s)
def left (s : S) := P.rest (A.B s) (A.W s)
inductive Reach (s : S) : List Pt → S → Prop where
  | start : Reach s [] s
  | step {v : S} {xs : List Pt} {x : Pt} : Reach s xs v → A.avail v x →
      Reach s (x::xs) (A.next v x)

/-- Three different possible answers to the SAME site, comparing positions
    reached from s in at most seven previous turns. No pass counts. -/
def can (s : S) (x y : Pt) :=
  ∃ xs t, A.Reach s xs t ∧ xs.length<8 ∧ A.avail t x ∧ y=A.reply t x ∧ y≠x
def threeAt (s : S) (x : Pt) :=
  ∃ a b c, [a,b,c].Nodup ∧ A.can s x a ∧ A.can s x b ∧ A.can s x c
def forecast (s : S) (f g : Pt → Pt) := ∀ x y, A.can s x y → y=f x ∨ y=g x

theorem nextClear {r : Pt} (c : P.openAt k (A.W s))
    (n : ¬(A.reply s r≠r ∧ P.line k (A.reply s r))) (v : A.avail s r) :
    P.openAt k (A.W (A.next s r)) := by
  rw [(A.legal _ _ v).2.2]
  rintro z h (⟨rfl,u⟩|u)
  · exact n ⟨u,h⟩
  exact c _ h u

theorem safeTwo (s : S) (e : k∈P.E) (c : P.openAt k (A.W s)) :
    ∃ x y, x≠y ∧ P.line k x ∧ P.line k y ∧ ¬A.B s x ∧ ¬A.B s y := by
  obtain ⟨x,h,b⟩ := A.safe s k e c
  have v : A.avail s x := ⟨h.1,b,c x h⟩
  obtain ⟨r,nb,nw⟩ := A.legal _ _ v
  by_cases good : A.reply s x≠x ∧ P.line k (A.reply s x)
  · exact ⟨x,_,good.1.symm,h,good.2,b,r.2.1⟩
  obtain ⟨y,d,m⟩ := A.safe _ k e (A.nextClear c good v)
  rw [nb] at m
  exact ⟨x,y,fun a => m (.inl a.symm),h,d,b,fun u => m (.inr u)⟩

variable {A} {xs : List Pt}
theorem Reach.black (h : A.Reach s xs t) (z : Pt) :
    A.B t z ↔ z∈xs ∨ A.B s z := by
  induction h with
  | start => simp
  | step _ v ih =>
    rw [(A.legal _ _ v).2.1]
    simp [played,ih,or_assoc]
theorem Reach.white (h : A.Reach s xs t) (z : Pt) : A.W s z → A.W t z := by
  induction h with
  | start => exact id
  | step _ v ih =>
    rw [(A.legal _ _ v).2.2]
    exact fun u => .inr (ih u)
theorem Reach.distinct (h : A.Reach s xs t) : xs.Nodup := by
  induction h with
  | start => simp
  | step h v ih =>
    exact List.nodup_cons.mpr ⟨fun m => v.2.1 ((h.black _).mpr (.inl m)),ih⟩
theorem Reach.back (h : A.Reach s xs t) (m : A.avail t x) : A.avail s x :=
  ⟨m.1,fun b => m.2.1 ((h.black _).mpr (.inr b)),fun w => m.2.2 (h.white _ w)⟩

variable (A)
theorem predict (s : S) (h : ∀ x, A.avail s x → ¬A.threeAt s x) :
    ∃ f g, A.forecast s f g := by
  have pair (x : Pt) : ∃ a b, ∀ y, A.can s x y → y=a ∨ y=b := by
    by_cases a0 : ∃ a, A.can s x a
    case neg => exact ⟨x,x,fun y w => False.elim (a0 ⟨y,w⟩)⟩
    obtain ⟨a,ca⟩ := a0
    by_cases b0 : ∃ b, A.can s x b ∧ a≠b
    case neg =>
      exact ⟨a,a,fun y w => .inl (Classical.byContradiction fun e => b0 ⟨y,w,Ne.symm e⟩)⟩
    obtain ⟨b,cb,ab⟩ := b0
    refine ⟨a,b,?_⟩
    intro y u
    by_cases p : y=a
    · exact .inl p
    by_cases q : y=b
    · exact .inr q
    have v : A.avail s x := by
      obtain ⟨_,_,hist,_,u0,_⟩ := u
      exact hist.back u0
    exact False.elim (h x v ⟨a,b,y,by simp [ab,Ne.symm p,Ne.symm q],ca,cb,u⟩)
  obtain ⟨f,hf⟩ := Classical.skolem.mp pair
  obtain ⟨g,hg⟩ := Classical.skolem.mp hf
  exact ⟨f,g,hg⟩

#print axioms predict
end Plan
end Flex.Grid.Patch
