import Sixth
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test

structure Paint where
  primary : Square → Dir
  many : Square → Prop

variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

abbrev Map := Square → Int

noncomputable def A (P : Paint) (d : Dir) (x : Square) := flag (P.primary x=d)
noncomputable def U (P : Paint) (d : Dir) (x : Square) := flag (P.many x ∧ P.primary x≠d)
noncomputable def F (P : Paint) (x : Square) := flag (P.many x)
noncomputable def score (P : Paint) (d : Dir) (x : Square) :=
  3*A P d x+2*U P d x

def span (f : Map) (d : Dir) (x : Square) : Int := six fun i => f (walk x d i)

noncomputable def countA (P : Paint) (d : Dir) (x : Square) :=
  span (A P d) d x
noncomputable def countU (P : Paint) (d : Dir) (x : Square) :=
  span (U P d) d x
noncomputable def surplus (P : Paint) (d : Dir) (x : Square) :=
  span (score P d) d x - 6
noncomputable def unmarked (P : Paint) (d : Dir) (x : Square) :=
  flag (countA P d x=0)

def valid (P : Paint) := ∀ d x, 0≤surplus P d x

theorem tally (P : Paint) (d : Dir) (x : Square) :
    surplus P d x=3*countA P d x+2*countU P d x-6 := by
  simp only [surplus,countA,countU,span,score,six]
  omega

theorem weight (P : Paint) (x : Square) :
    A P .hori x + A P .vert x + A P .up x + A P .down x = 1 ∧
    F P x ≤ U P .hori x + U P .vert x ∧
    score P .hori x + score P .vert x + score P .up x + score P .down x = 3+6*F P x := by
  by_cases w : P.many x <;> cases k : P.primary x <;>
    simp [score,A,U,F,flag,k,w]

theorem small (P : Paint) (d : Dir) (x : Square) :
    0≤A P d x ∧ A P d x≤1 ∧ 0≤U P d x ∧ U P d x≤1 ∧
    0≤score P d x ∧ score P d x≤3 ∧ U P d x≤F P x := by
  by_cases v : P.primary x=d <;> by_cases m : P.many x <;>
    simp [A,U,F,score,flag,m,v]

theorem spanLim {k : Int} (f : Map) (w : ∀ x, 0≤f x ∧ f x≤k) (d : Dir) (x : Square) :
    0≤span f d x ∧ span f d x≤6*k := by
  have := w (walk x d 0)
  have := w (walk x d 1)
  have := w (walk x d 2)
  have := w (walk x d 3)
  have := w (walk x d 4)
  have := w (walk x d 5)
  simp only [span,six];omega

theorem localFacts (u : valid P) (d : Dir) (x : Square) :
    0≤countA P d x ∧ countA P d x≤6 ∧ 0≤countU P d x ∧ countU P d x≤6 ∧
    0≤surplus P d x ∧ surplus P d x≤12 ∧
    3*countA P d x≤6+surplus P d x ∧
    (0<countU P d x → countA P d x≤surplus P d x) ∧
    countU P d x≤3*unmarked P d x+2*surplus P d x ∧
    (countA P d x=1 → 1≤surplus P d x) := by
  have a : 0≤countA P d x ∧ countA P d x≤6 :=
    spanLim _ (k:=1) (fun i => markLim _) _ _
  have b : 0≤countU P d x ∧ countU P d x≤6 :=
    spanLim _ (k:=1) (fun i => markLim _) _ _
  have c := (spanLim (score P d) (k:=3)
    (fun i => ⟨(small _ _ _).2.2.2.2.1,(small _ _ _).2.2.2.2.2.1⟩) d x).2
  have : surplus P d x≤12 := by unfold surplus;omega
  have := u d x
  have := tally P d x
  unfold unmarked
  by_cases t : countA P d x=0
  · rw [markOn t];omega
  rw [markOff t];omega

theorem paint {X : Type} (W : Player X (fun _ => True)) (s : X) (h : W.board s=(fun _ => free)) :
    ∃ P, valid P ∧ P.many=responsive W s := by
  have pick (x : Square) : ∃ d, (∀ e, firstIn W s e x → e=d) ∧
      (¬responsive W s x → ∀ e, Test.live W s e x → e=d) := by
    by_cases f : ∃ d, firstIn W s d x
    · obtain ⟨d,v⟩ := f
      exact ⟨d,fun _ k => single k v,fun n e k => Classical.byContradiction
        fun b => n ⟨e,d,b,k,.inl v⟩⟩
    by_cases a : ∃ d, Test.live W s d x
    · obtain ⟨d,v⟩ := a
      exact ⟨d,fun _ k => (f ⟨_,k⟩).elim,fun n e k => Classical.byContradiction
        fun b => n ⟨e,d,b,k,v⟩⟩
    exact ⟨.vert,fun _ k => (f ⟨_,k⟩).elim,fun _ _ k => (a ⟨_,k⟩).elim⟩
  obtain ⟨p,k⟩ := Classical.skolem.mp pick
  let P : Paint := ⟨p,responsive W s⟩
  have bound (d : Dir) (x : Square) : tax W s d x≤score P d x := by
    by_cases e : p x=d
    · have := (limits W s d x).2
      simp [score,A,U,P,e,flag];exact this
    have t : ¬firstIn W s d x := fun q => e ((k x).1 _ q).symm
    by_cases y : responsive W s x
    · have := markLim (Test.live W s d x)
      unfold tax
      rw [markOff t]
      have v : score P d x=2 := by simp [score,A,U,P,e,flag,y]
      omega
    have a : ¬Test.live W s d x := fun q => e ((k x).2 y _ q).symm
    unfold tax
    rw [markOff t,markOff a]
    exact (small _ _ _).2.2.2.2.1
  refine ⟨P,?_,rfl⟩
  intro d x
  have m : frame (fun _ => True) x d := fun _ _ _ => trivial
  have g : empty8 (W.board s) x d := by intro i _ _;rw [h]
  have := total m g
  have := bound d (walk x d 0)
  have := bound d (walk x d 1)
  have := bound d (walk x d 2)
  have := bound d (walk x d 3)
  have := bound d (walk x d 4)
  have := bound d (walk x d 5)
  simp only [span,surplus,six] at *
  omega

#print axioms localFacts
#print axioms paint
end Threats.Density.Strict

