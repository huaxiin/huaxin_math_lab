import Forecast
open Relay Relay.Mark
namespace Threats.Test.Forecast
open Arrow Correlation Octet Density Short
variable {X : Type} {S : Square → Prop} {s r : X}
variable (W : Player X S)

/-- Enough space at all states, which may be histories. A strip of
    height at least eight suffices. -/
def room := ∀ s : X, ∃ a b, ∀ x, region a b x → S x ∧ W.board s x=free

theorem space (h : ∀ x, Speed.strip 8 x → S x)
    (fin : ∀ s, Speed.bounded (W.board s)) : room W := by
  intro u
  obtain ⟨m,low,top⟩ := fin u
  refine ⟨m+2,0,?_⟩
  intro x e
  unfold region at e
  refine ⟨h _ (by unfold Speed.strip;omega),?_⟩
  apply Classical.byContradiction
  intro neq
  have := top _ neq
  omega

/-- A predictor sees the state at the start of a short block and assigns
    ONE direction per square. It is held fixed within this block. -/
theorem repeated (h : room W) (P : X → Prediction) (s : X) :
    ∃ f : Nat → X, f 0=s ∧ ∀ i, breach W (P (f i)) (f i) (f (i+1)) := by
  have step (v : X) : ∃ t, breach W (P v) v t := by
    obtain ⟨a,b,g⟩ := h v
    obtain ⟨_,_,_,q⟩ := choose a b (P v)
    exact execute q g
  let go := fun z => Classical.choose (step z)
  let f : Nat → X := Nat.rec s (fun _ z => go z)
  exact ⟨f,rfl,fun i => Classical.choose_spec (step (f i))⟩

def covers (p : Prediction) (s : X) := ∀ x, S x → W.board s x=free → ∀ y,
  New (W.board s) (W.board (W.next s x)) y → nearby x y →
  coord (p x) x=coord (p x) y

theorem guess (s : X) : ∃ p, covers W p s := by
  have one (x : Square) : ∃ d : Dir, S x → W.board s x=free → ∀ y,
      New (W.board s) (W.board (W.next s x)) y → nearby x y →
      coord d x=coord d y := by
    by_cases t : ∃ y, New (W.board s) (W.board (W.next s x)) y ∧ nearby x y
    · obtain ⟨_,a,d,i,_,_,_,rfl⟩ := t
      refine ⟨d,?_⟩
      intro b l y e _
      rw [(W.legal s x b l).unique _ _ e a]
      exact (Density.same (lane x d) i).symm
    exact ⟨.hori,fun _ _ y a z => (t ⟨y,a,z⟩).elim⟩
  exact Classical.skolem.mp one

theorem clean {x : Square} (h : Chain W s n r) (a : W.board r x=free) :
    W.board s x=free := by
  induction h with
  | nil => exact a
  | @snoc n t _ z b u ih =>
    apply ih
    have e := W.legal t z b u
    by_cases k : x=z
    · rw [k];exact u
    rcases e.rest x k with f|f
    · exact f.symm.trans a
    exact f.1

/-- Actual last move is not how this same defense would have answered
    an immediate attack at x from the start of the block. We also show
    that the compared move x was legal then. -/
def switched (s t : X) :=
  ∃ n r x y, 1≤n ∧ n≤4 ∧ Chain W s n r ∧ S x ∧
    W.board s x=free ∧ W.board r x=free ∧ t=W.next r x ∧
    New (W.board r) (W.board t) y ∧ nearby x y ∧
    ¬New (W.board s) (W.board (W.next s x)) y

theorem convert {p : Prediction} {t : X} (h : covers W p s) (a : breach W p s t) :
    switched W s t := by
  obtain ⟨n,r,x,y,u,c,b,l,rfl,e,q,out⟩ := a
  have f := clean W c l
  have v : ¬New (W.board s) (W.board (W.next s x)) y :=
    fun j => out (h x b f y j q)
  have k : 1≤n := by
    by_cases z : n=0
    · subst n
      cases c
      exact (v e).elim
    omega
  exact ⟨n,r,x,y,k,u,c,b,f,l,rfl,e,q,v⟩

/-- One infinite play. Its consecutive blocks have 2 through 5 rounds.
    Every block finishes with a witnessed change from an immediate
    response. No table, locality or injectivity assumptions. -/
theorem inOnePlay (h : room W) (s : X) :
    ∃ f : Nat → X, f 0=s ∧ ∀ i, switched W (f i) (f (i+1)) := by
  obtain ⟨P,ok⟩ := Classical.skolem.mp (guess W)
  obtain ⟨f,g,y⟩ := repeated W h P s
  exact ⟨f,g,fun i => convert W (ok _) (y i)⟩

#print axioms space
#print axioms repeated
#print axioms inOnePlay
end Threats.Test.Forecast

