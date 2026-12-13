import ManyDirections
open Relay Relay.Mark
namespace Threats.Test.Forecast
open Arrow Correlation Octet Density Short
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {k : Int}
variable {W : Player X S} {s r : X} {n : Nat}

abbrev Prediction := Square → Dir

/-- Five predetermined black cells on a common line, in increasing
    order. The six core cells have offsets 0 through 5 and k is skipped. -/
def plan (a b : Int) (p : Prediction) (o : Square) (d : Dir) (k : Int) :=
  0≤k ∧ k≤5 ∧ (∀ j, -1≤j → j≤6 → region a b (walk o d j)) ∧
  ∀ i, 0≤i → i≤5 → i≠k → p (walk o d i)≠d

/-- This part does not depend on the defense, even on its first reply. -/
theorem choose (a b : Int) (p : Prediction) :
    ∃ o d k, plan a b p o d k := by
  have step (x : Square) (d : Dir) : unit x (walk x d 1) := by
    cases d <;> simp only [unit,walk,ne_eq,Prod.ext_iff] <;> omega
  let t : Table := ⟨fun x => walk x (p x) 1,p,fun x => step x (p x),
    fun x => (Density.same (lane x (p x)) 1).symm⟩
  obtain ⟨u,l,_,z,g,h⟩ := hole t a b [] (by decide)
  obtain ⟨i,w,v,rfl⟩ := Short.inside g
  refine ⟨atPoint a b u 1,face u,i-1,by omega,by omega,?_,?_⟩
  · intro j e f
    rw [Test.along]
    exact halo _ _ _ _ l (by omega) (by omega)
  intro j e f ne
  apply h _ (middle a b u j e f)
  intro eq
  have h' := Test.along a b u (i-1)
  rw [show i-1+1=i by omega] at h'
  exact ne (different (lane (atPoint a b u 1) (face u)) j (i-1) (eq.trans h'.symm))

/-- n actual rounds from the same play. -/
inductive Chain (W : Player X S) (s : X) : Nat → X → Prop where
  | nil : Chain W s 0 s
  | snoc {n : Nat} {r : X} (prev : Chain W s n r) (x : Square) (b : S x)
      (u : W.board r x=free) : Chain W s (n+1) (W.next r x)

theorem count (h : frame S o d) (l : 0≤k) (q : Probe W s o d k n r) :
    ∃ j, Chain W s j r ∧ (j:Int)=n-(if k<(n:Int) then 1 else 0) := by
  induction q with
  | start => exact ⟨0,.nil,by split <;> omega⟩
  | @«omit» m y _ e ih =>
    obtain ⟨j,t,a⟩ := ih
    exact ⟨j,t,by split at * <;> omega⟩
  | @take m y _ a b c _ ih =>
    obtain ⟨j,t,g⟩ := ih
    exact ⟨j+1,.snoc t _ (h _ (by omega) (by omega)) c,by split at * <;> omega⟩

def nearby (x y : Square) :=
  ∃ d : Dir, ∃ i : Int, -6≤i ∧ i≤6 ∧ i≠0 ∧ y=walk x d i

/-- A genuine last response along a different line. No restriction on
    any of the defender's other responses, even if they are passes. -/
def breach (W : Player X S) (p : Prediction) (s t : X) :=
  ∃ n r x y, n≤4 ∧ Chain W s n r ∧ S x ∧ W.board r x=free ∧
    t=W.next r x ∧ New (W.board r) (W.board t) y ∧
    nearby x y ∧ coord (p x) x≠coord (p x) y

theorem execute {a b : Int} {p : Prediction} (g : plan a b p o d k)
    (e : ∀ x, region a b x → S x ∧ W.board s x=free) :
    ∃ t, breach W p s t := by
  obtain ⟨lo,hi,bnd,hp⟩ := g
  have frame0 : frame S o d := fun i l u => (e _ (bnd i l u)).1
  have e0 : empty8 (W.board s) o d := fun i l u => (e _ (bnd i l u)).2
  have existsHit : ∃ n : Nat, n≤5 ∧ (n:Int)≠k ∧ ∃ r, Probe W s o d k n r ∧
      W.board r (walk o d n)=free ∧ ¬miss W r o d n := by
    apply Classical.byContradiction
    intro no
    have trace (n : Nat) (u : n≤6) : ∃ r, Probe W s o d k n r := by
      induction n with
      | zero => exact ⟨s,.start⟩
      | succ n ih =>
        obtain ⟨r,p⟩ := ih (by omega)
        by_cases a : (n:Int)=k
        · exact ⟨r,.omit p a⟩
        have f := (filled frame0 e0 p n (by omega) (by omega)).2 (by omega)
        have m : miss W r o d n := by
          apply Classical.byContradiction
          intro b
          exact no ⟨n,by omega,a,r,p,f,b⟩
        exact ⟨_,.take p a (by omega) f m⟩
    obtain ⟨r,p⟩ := trace 6 (by decide)
    have a := filled frame0 e0 p
    exact cannot W r frame0 lo hi
      (fun j u v z => (a _ (by omega) (by omega)).1 (by omega))
      ((a _ (by omega) (by omega)).2 (by omega))
      ((a _ (by omega) (by omega)).2 (by omega))
      ((a _ (by omega) (by omega)).2 (by omega))
  obtain ⟨n,u,v,r,w,f,z⟩ := existsHit
  obtain ⟨j,C,M⟩ := count frame0 lo w
  have t : j≤4 ∧ Chain W s j r := ⟨by split at M <;> omega,C⟩
  have hit : ∃ i : Int, -1≤i ∧ i≤6 ∧
      New (W.board r) (W.board (W.next r (walk o d n))) (walk o d i) := by
    apply Classical.byContradiction
    intro no
    exact z (fun i l u q => no ⟨i,l,u,q⟩)
  obtain ⟨i,l,m,q⟩ := hit
  have b := frame0 n (by omega) (by omega)
  have ne : walk o d n≠walk o d i := by
    intro eq
    have y := q.2
    rw [←eq,(W.legal r _ b f).attack] at y
    contradiction
  refine ⟨_,j,r,walk o d n,walk o d i,t.1,t.2,b,f,rfl,q,?_,?_⟩
  · have ni : i≠(n:Int) := fun h => ne (by rw [h])
    exact ⟨d,i-n,by omega,by omega,by omega,by cases d <;> apply Prod.ext <;> simp only [walk] <;> omega⟩
  intro par
  exact ne (pointByTwo _ _ (hp n (by omega) (by omega) v) par
    ((Density.same (lane o d) n).trans (Density.same (lane o d) i).symm))

#print axioms choose
#print axioms execute
end Threats.Test.Forecast

