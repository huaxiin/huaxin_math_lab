import Score
noncomputable section
open Classical
namespace Flex.Grid.Patch.Plan
open Board
universe u
variable {S : Type u} {P : Patch 6} {x y : Pt} {s t : S} {k : Nat}
variable (A : P.Plan S)

structure Event (A : P.Plan S) (f g : Pt → Pt) (s t : S) : Prop where
  occurs : ∃ xs v x, A.Reach s xs v ∧ xs.length<8 ∧ A.avail v x ∧
    A.reply v x≠x ∧ A.reply v x≠f x ∧ A.reply v x≠g x ∧ t=A.next v x

variable {A} {f g : Pt → Pt}
theorem actual (h : ¬A.forecast s f g) : ∃ t, A.Event f g s t := by
  unfold forecast at h
  obtain ⟨x,m⟩ := not_forall.mp h
  obtain ⟨y,u⟩ := not_forall.mp m
  obtain ⟨⟨xs,v,r,w,a,rfl,d⟩,n⟩ := not_imp.mp u
  exact ⟨_,⟨xs,v,x,r,w,a,d,fun e => n (.inl e),fun e => n (.inr e),rfl⟩⟩

theorem Event.bound (h : A.Event f g s t) :
    ∃ xs, A.Reach s xs t ∧ 1≤xs.length ∧ xs.length≤8 := by
  obtain ⟨xs,v,x,r,w,a,_,_,_,rfl⟩ := h.occurs
  exact ⟨_,r.step a,by simp,by simp;omega⟩

theorem Event.cost (h : A.Event f g s t) : A.score s ≤ A.score t+656 := by
  obtain ⟨xs,r,_,v⟩ := h.bound
  have e := costPath r
  omega

/-- Forecasts may be completely revised at every successive meeting.
    Each event certifies an actual non-pass answer outside both predictions. -/
inductive Series (A : P.Plan S) (F G : S → Pt → Pt) : S → Nat → S → Prop where
  | start {s : S} : Series A F G s 0 s
  | cons {s t v : S} {n : Nat} : A.Event (F s) (G s) s t →
      Series A F G t n v → Series A F G s (n+1) v

theorem deviations (F G : S → Pt → Pt) {n : Nat}
    (h : 656*(n:Int)<A.score s+656) :
    ∃ t, A.Series F G s n t := by
  induction n generalizing s with
  | zero => exact ⟨s,.start⟩
  | succ n ih =>
    have high : 15*(A.left s).V.length < 4*(A.left s).E.length := by
      unfold score at h
      omega
    obtain ⟨t,e⟩ := actual (breach (f:=F s) (g:=G s) high)
    have := e.cost
    obtain ⟨v,g⟩ := ih (s:=t) (by omega)
    exact ⟨_,.cons e g⟩

theorem phaseForecast (c : Nat) (large : 5*P.V.length < 8*(P.group c).length)
    (b : A.B s = blank) (w : A.W s = blank) (f g : Pt → Pt) :
    ∃ t, A.Event f g s t := by
  apply actual
  intro z
  have u := onePhase (simulation z) c
  have eq : A.left s=P := by rw [left,b,w,fresh]
  rw [eq] at u
  omega
end Flex.Grid.Patch.Plan

namespace Flex.Grid
open Board Patch.Plan
universe u
def study (m n : Nat) := make (width m) (width n) (aligned m n) (alignedNd m n)
theorem studyCount (m n : Nat) :
    (study m n).V.length = width m*width n ∧
    ((study m n).group 0).length =
    m*width n+width m*n + (width m-6)*n + (width m-6)*n := by
  refine ⟨boxSize _ _,?_⟩
  have e : (study m n).group 0=List.range (aligned m n).length := by
    apply List.filter_eq_self.mpr
    intro k u
    apply decide_eq_true
    have r : atIndex (aligned m n) k∈aligned m n := atMem u
    simp only [aligned,List.mem_append] at r
    rcases r with ((a|a)|a)|a <;> exact (inStripe a).2
  rw [e,List.length_range]
  simp [aligned,stripe,zone,Nat.add_assoc]

theorem eight13 {S : Type u} (A : (study 105 2).Plan S) (s : S)
    (b : A.B s=blank) (w : A.W s=blank) (f g : Pt → Pt) : ∃ t, A.Event f g s t := by
  apply phaseForecast 0 _ b w
  rw [(studyCount 105 2).1,(studyCount 105 2).2]
  decide

theorem eight67 {S : Type u} (A : (study 11 11).Plan S) (s : S)
    (b : A.B s=blank) (w : A.W s=blank) (f g : Pt → Pt) : ∃ t, A.Event f g s t := by
  apply phaseForecast 0 _ b w
  rw [(studyCount 11 11).1,(studyCount 11 11).2]
  decide

#print axioms eight13
#print axioms eight67
#print axioms deviations
end Flex.Grid
