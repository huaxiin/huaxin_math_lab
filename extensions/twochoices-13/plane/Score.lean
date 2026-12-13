import Forecast8
noncomputable section
open Classical
namespace Flex.Grid.Patch.Plan
open Board
universe u
variable {S : Type u} {P : Patch 6} {x y : Pt} {s t : S} {k : Nat}
variable (A : P.Plan S)
def score (s : S) : Int :=
  4*((A.left s).E.length:Int) - 15*((A.left s).V.length:Int)
variable {A}

theorem outsideStep (v : A.avail s x) (e : A.reply s x=x) :
    A.score s ≤ A.score (A.next s x) := by
  have w := (A.legal _ _ v).2.2
  rw [e,show added (A.W s) x x=A.W s by funext z; simp [added]] at w
  have a : (A.left (A.next s x)).V ⊆ (A.left s).V := by
    intro z q
    obtain ⟨a,b,c⟩ := restV.mp q
    rw [(A.legal _ _ v).2.1] at b
    rw [w] at c
    exact restV.mpr ⟨a,fun m => b (.inr m),c⟩
  have h := (A.left _).nv.length_le_of_subset a
  have b : (A.left (A.next s x)).E = (A.left s).E := by simp [left,rest,w]
  unfold score
  rw [b]
  omega

theorem playedStep (v : A.avail s x) (e : A.reply s x ≠ x) :
    A.score s ≤ A.score (A.next s x) + 82 := by
  obtain ⟨y,b,w⟩ := A.legal _ _ v
  let N := A.left (A.next s x)
  let F := A.left s
  have n : (x::A.reply s x::N.V).Nodup := by
    have nx : x∉N.V := fun a =>
      (restV.mp a).2.1 (by rw [b]; exact .inl rfl)
    have ny : A.reply s x∉N.V := fun a =>
      (restV.mp a).2.2 (by rw [w];exact .inl ⟨rfl,e⟩)
    exact List.nodup_cons.mpr ⟨by simp [nx,e.symm],List.nodup_cons.mpr ⟨ny,N.nv⟩⟩
  have h : x::A.reply s x::N.V ⊆ F.V := by
    intro z q
    rcases List.mem_cons.mp q with rfl|r
    · exact restV.mpr v
    rcases List.mem_cons.mp r with rfl|r0
    · exact restV.mpr y
    obtain ⟨m,d,j⟩ := restV.mp r0
    rw [b] at d;rw [w] at j
    exact restV.mpr ⟨m,fun u => d (.inr u),fun u => j (.inr u)⟩
  have m := n.length_le_of_subset h
  rw [List.length_cons,List.length_cons] at m
  let G := F.E.filter (fun k => decide ((F.w k).covers 6 (A.reply s x)))
  have hit : G.length ≤ 28 := F.countHit _
  have incl : F.E ⊆ N.E ++ G := by
    intro k h0
    obtain ⟨base,c⟩ := restE.mp h0
    apply List.mem_append.mpr
    by_cases a : (F.w k).covers 6 (A.reply s x)
    · exact .inr (List.mem_filter.mpr ⟨h0,decide_eq_true a⟩)
    exact .inl (restE.mpr ⟨base,A.nextClear c (fun q => a q.2.2) v⟩)
  have bound := F.ne.length_le_of_subset incl
  rw [List.length_append] at bound
  change 4*(F.E.length:Int) - 15*(F.V.length:Int) ≤
    4*(N.E.length:Int) - 15*(N.V.length:Int) + 82
  omega

theorem stepCost (v : A.avail s x) : A.score s ≤ A.score (A.next s x)+82 := by
  by_cases u : A.reply s x=x
  · have t := outsideStep v u;omega
  exact playedStep v u

theorem costPath {xs} (v : A.Reach s xs t) :
    A.score s ≤ A.score t + 82*(xs.length:Int) := by
  induction v with
  | start => simp
  | step _ h ih =>
    have := stepCost h
    rw [List.length_cons]
    omega

theorem force (u : 0 < A.score s) : ∃ x, A.avail s x ∧ A.threeAt s x := by
  apply select
  unfold score at u
  omega

/-- One actual play visiting many sites with three possible responses.
    At each step the three replies are compared using short continuations
    from that very state. Only one reply is made in the actual game. -/
inductive RichPath (A : P.Plan S) : S → Nat → S → Prop where
  | start {s : S} : RichPath A s 0 s
  | cons {s t : S} {x : Pt} {n : Nat} : A.avail s x → A.threeAt s x → RichPath A (A.next s x) n t →
      RichPath A s (n+1) t

theorem many {n : Nat} (u : 82*(n:Int)<A.score s+82) :
    ∃ t, A.RichPath s n t := by
  induction n generalizing s with
  | zero => exact ⟨s,.start⟩
  | succ n ih =>
    obtain ⟨x,v,w⟩ := force (A:=A) (s:=s) (by omega)
    have a := stepCost v
    obtain ⟨t,b⟩ := ih (s:=A.next s x) (by omega)
    exact ⟨_,.cons v w b⟩
#print axioms many
end Flex.Grid.Patch.Plan
