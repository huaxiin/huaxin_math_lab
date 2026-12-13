import SixCharge
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {i j : Int}
variable {W : Player X S} {s r : X} {n : Nat}

theorem pointed (h : frame S o d) (a : 0≤i) (b : i≤5)
    (f : W.board r (walk o d i)=free) (v : ¬miss W r o d i) :
    ∃ y, New (W.board r) (W.board (W.next r (walk o d i))) y ∧
        walk o d i≠y ∧ coord d (walk o d i)=coord d y := by
  have k := W.legal r _ (h i (by omega) (by omega)) f
  have m : ∃ j : Int, -1≤j ∧ j≤6 ∧
      New (W.board r) (W.board (W.next r (walk o d i))) (walk o d j) := by
    apply Classical.byContradiction
    intro no
    exact v (fun j e l t => no ⟨j,e,l,t⟩)
  obtain ⟨j,_,_,t⟩ := m
  refine ⟨_,t,?_,(Density.same (lane o d) i).trans (Density.same (lane o d) j).symm⟩
  intro u
  have g := t.2
  rw [←u,k.attack] at g
  contradiction

def witness (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  S x ∧ W.board s x=free ∧ ∃ y, New (W.board s) (W.board (W.next s x)) y ∧
    x≠y ∧ coord d x=coord d y

theorem firstWitness (t : firstIn W s d x) : witness W s d x := by
  obtain ⟨o,h,e,i,a,b,rfl,z⟩ := t
  have f := e i (by omega) (by omega)
  exact ⟨h i (by omega) (by omega),f,pointed h a b f z⟩

theorem someWitness (t : live W s d x) : ∃ r, witness W r d x := by
  rcases t with h|⟨o,h,_,_,_,_,_,_,_,_,m,l,_,_,rfl,r,_,f,z⟩
  · exact ⟨s,firstWitness h⟩
  exact ⟨r,h m (by omega) (by omega),f,pointed h (by omega) (by omega) f z⟩

theorem single {e : Dir} (p : firstIn W s d x) (q : firstIn W s e x) : d=e := by
  obtain ⟨b,c,y,v,u,j⟩ := firstWitness p
  obtain ⟨_,_,z,f,_,i⟩ := firstWitness q
  have k := (W.legal _ _ b c).unique _ _ v f
  subst z
  exact Classical.byContradiction fun g => u (pointByTwo _ _ g j i)

def responsive (W : Player X S) (s : X) (x : Square) := manyWays (live W s) x

theorem genuine (p : responsive W s x) :
    ∃ r y u z, y≠z ∧ W.board r x=free ∧ W.board u x=free ∧
      New (W.board r) (W.board (W.next r x)) y ∧
      New (W.board u) (W.board (W.next u x)) z := by
  obtain ⟨d,e,w,t,f⟩ := p
  obtain ⟨r,_,b,y,k,m,l⟩ := someWitness t
  obtain ⟨u,_,g,z,c,_,h⟩ := someWitness f
  refine ⟨r,y,u,z,?_,b,g,k,c⟩
  intro eq;subst z
  exact m (pointByTwo _ _ w l h)

theorem cap (W : Player X S) (s : X) (x : Square) :
    tax W s .hori x+tax W s .vert x+tax W s .up x+tax W s .down x ≤
    3+6*flag (responsive W s x) := by
  have z : ¬manyWays (firstIn W s) x := by
    rintro ⟨d,e,n,m,k⟩
    exact n (single m k)
  have a := capacity (firstIn W s) x
  rw [markOff z] at a
  have := capacity (live W s) x
  unfold tax responsive
  omega

#print axioms single
#print axioms genuine
#print axioms cap
end Threats.Test

