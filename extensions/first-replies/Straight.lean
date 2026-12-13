import Player
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}

variable {W : Player X S} {s r : X} {n : Nat}

theorem filled (h : frame S o d) (e : empty8 (W.board s) o d)
    (p : Probe W s o d i n r) :
    ∀ j : Int, -1≤j → j≤6 →
    ((0≤j ∧ j<n ∧ j≠i) → W.board r (walk o d j)=black) ∧
    (¬ (0≤j ∧ j<n ∧ j≠i) → W.board r (walk o d j)=free) := by
  induction p with
  | start =>
    intro j l u
    exact ⟨fun k => by omega,fun _ => e _ l u⟩
  | @«omit» m y _ k ih =>
    intro j l u
    have a := ih _ l u
    exact ⟨fun b => a.1 (by omega),fun b => a.2 (by omega)⟩
  | @take m y _ k _ f z ih =>
    intro j l u
    have t := W.legal y _ (h m (by omega) (by omega)) f
    by_cases a : j=(m:Int)
    · subst j;exact ⟨fun _ => t.attack,fun b => by omega⟩
    have b := (t.rest (walk o d j)
      (fun g => a (different (lane o d) j m g))).resolve_right (z j l u)
    have a' := ih j l u
    rw [b]
    exact ⟨fun w => a'.1 (by omega),fun w => a'.2 (by omega)⟩

def seen (W : Player X S) (s : X) (o : Square) (d : Dir) (x : Square) :=
  ∃ k : Int, 0≤k ∧ k≤5 ∧ ∃ n : Nat, n≤5 ∧ (n:Int)≠k ∧ x=walk o d n ∧
    ∃ r, Probe W s o d k n r ∧ W.board r x=free ∧ ¬miss W r o d n

theorem omitted (h : frame S o d) (e : empty8 (W.board s) o d)
    (l : 0≤i) (k : i≤5) :
    ∃ j : Int, 0≤j ∧ j≤5 ∧ j≠i ∧ seen W s o d (walk o d j) := by
  apply Classical.byContradiction
  intro no
  have trace (n : Nat) (u : n≤6) : ∃ r, Probe W s o d i n r := by
    induction n with
    | zero => exact ⟨s,.start⟩
    | succ n ih =>
      obtain ⟨r,p⟩ := ih (by omega)
      by_cases a : (n:Int)=i
      · exact ⟨r,.omit p a⟩
      have f := (filled h e p n (by omega) (by omega)).2 (by omega)
      have m : miss W r o d n := by
        apply Classical.byContradiction
        intro b
        exact no ⟨n,by omega,by omega,a,i,l,k,n,by omega,a,rfl,r,p,f,b⟩
      exact ⟨_,.take p a (by omega) f m⟩
  obtain ⟨r,p⟩ := trace 6 (by decide)
  have a := filled h e p
  exact cannot W r h l k
    (fun j u v z => (a _ (by omega) (by omega)).1 (by omega))
    ((a _ (by omega) (by omega)).2 (by omega))
    ((a _ (by omega) (by omega)).2 (by omega))
    ((a _ (by omega) (by omega)).2 (by omega))

theorem twoOn (h : frame S o d) (e : empty8 (W.board s) o d) :
    ∃ i j : Int, 0≤i ∧ i≤5 ∧ 0≤j ∧ j≤5 ∧ i≠j ∧
      seen W s o d (walk o d i) ∧ seen W s o d (walk o d j) := by
  obtain ⟨j,a,b,_,t⟩ := omitted h e (i:=0) (by decide) (by decide)
  obtain ⟨i,l,k,y,w⟩ := omitted h e a b
  exact ⟨i,j,l,k,a,b,y,w,t⟩

theorem twoHits (h : frame S o d) (e : empty8 (W.board s) o d) :
    ∃ i j : Int, 0≤i ∧ i≤5 ∧ 0≤j ∧ j≤5 ∧ i≠j ∧
      answers W s d (walk o d i) ∧ answers W s d (walk o d j) := by
  obtain ⟨i,j,l,k,a,b,y,w,t⟩ := twoOn h e
  exact ⟨i,j,l,k,a,b,y,⟨o,h,e,w⟩,o,h,e,t⟩

/-- Read off a nontrivial response from a positive test. -/
theorem replies (z : answers W s d x) :
    ∃ r y, W.board r x=free ∧ New (W.board r) (W.board (W.next r x)) y ∧
      x≠y ∧ coord d x=coord d y := by
  obtain ⟨o,h,_,_,_,_,n,l,_,rfl,r,_,m,u⟩ := z
  have k := W.legal r _ (h n (by omega) (by omega)) m
  have a : ∃ j : Int, -1≤j ∧ j≤6 ∧
      New (W.board r) (W.board (W.next r (walk o d n))) (walk o d j) := by
    apply Classical.byContradiction
    intro no
    exact u (fun j e l f => no ⟨j,e,l,f⟩)
  obtain ⟨j,_,_,t⟩ := a
  refine ⟨r,_,m,t,?_,(Density.same (lane o d) n).trans (Density.same (lane o d) j).symm⟩
  intro b
  have v := t.2
  rw [←b,k.attack] at v
  contradiction

def bends (W : Player X S) (s : X) (x : Square) :=
  ∃ d e, d≠e ∧ answers W s d x ∧ answers W s e x

theorem changed (w : bends W s x) :
    ∃ r y u z, y≠z ∧ W.board r x=free ∧ W.board u x=free ∧
      New (W.board r) (W.board (W.next r x)) y ∧
      New (W.board u) (W.board (W.next u x)) z := by
  obtain ⟨d,e,t,k,j⟩ := w
  obtain ⟨r,y,v,f,b,l⟩ := replies k
  obtain ⟨u,z,m,a,_,i⟩ := replies j
  refine ⟨r,y,u,z,?_,v,m,f,a⟩
  intro h
  subst z
  exact b (pointByTwo d e t l i)

#print axioms twoHits
#print axioms changed
end Threats.Test

