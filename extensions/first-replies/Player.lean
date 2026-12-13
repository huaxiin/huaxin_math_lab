import RepeatFive
import Four35
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}

/-- Deterministic policy, with arbitrary internal state. S is the board.
    A standard defense has no black cells outside S. A pass is allowed. -/
structure Player (X : Type) (S : Square → Prop) where
  board : X → Board Square
  next : X → Square → X
  safe : ∀ s, ¬loss lines (board s)
  legal : ∀ s x, S x → board s x=free → Turn (board s) x (board (next s x))

def frame (S : Square → Prop) (o : Square) (d : Dir) :=
  ∀ j : Int, -1≤j → j≤6 → S (walk o d j)

def empty8 (q : Board Square) (o : Square) (d : Dir) :=
  ∀ j : Int, -1≤j → j≤6 → q (walk o d j)=free

variable {W : Player X S} {s r : X}

theorem must (W : Player X S) (s : X) (a i : Int) (b : S (walk o d i))
    (f : ∀ j, a≤j → j≤a+6 → j≠i → W.board s (walk o d j)=black) :
    W.board s (walk o d i)=white := by
  obtain ⟨g,h,v⟩ := Density.segment (lane o d) a
  cases t : W.board s (walk o d i) with
  | white => rfl
  | black =>
    apply False.elim
    apply W.safe s
    refine ⟨g,h,?_⟩
    intro z k
    obtain ⟨j,m,n,rfl⟩ := v _ k
    by_cases e : j=i
    · subst j; exact t
    exact f _ m n e
  | free =>
    have u := W.legal s _ b t
    apply False.elim
    apply W.safe (W.next s _)
    refine ⟨g,h,?_⟩
    intro z k
    obtain ⟨j,m,n,rfl⟩ := v _ k
    by_cases e : j=i
    · subst j; exact u.attack
    exact keeps u _ (f _ m n e)

theorem cannot (W : Player X S) (s : X) (h : frame S o d) (l : 0≤i) (k : i≤5)
    (f : ∀ j, 0≤j → j≤5 → j≠i → W.board s (walk o d j)=black)
    (m : W.board s (walk o d i)=free)
    (u : W.board s (walk o d (-1))=free) (v : W.board s (walk o d 6)=free) :
    False := by
  let x := walk o d i
  have t := W.legal s _ (h i (by omega) (by omega)) m
  have a (j : Int) (b : 0≤j) (c : j≤5) : W.board (W.next s x) (walk o d j)=black := by
    by_cases e : j=i
    · subst j;exact t.attack
    exact keeps t _ (f _ b c e)
  have r := must W (W.next s x) (-1) (-1) (h _ (by decide) (by decide))
    (fun j y z w => a _ (by omega) (by omega))
  have q := must W (W.next s x) 0 6 (h _ (by decide) (by decide))
    (fun j y z w => a _ (by omega) (by omega))
  have e := different (lane o d) (-1) 6 (t.unique _ _ ⟨u,r⟩ ⟨v,q⟩)
  omega

/-- The first n indices have been processed, skipping one specified
    index. Every actual response so far was outside the eight sites. -/
def miss (W : Player X S) (s : X) (o : Square) (d : Dir) (i : Int) :=
  ∀ j : Int, -1≤j → j≤6 →
    ¬New (W.board s) (W.board (W.next s (walk o d i))) (walk o d j)

inductive Probe (W : Player X S) (s : X) (o : Square) (d : Dir) (skip : Int) :
    Nat → X → Prop where
  | start : Probe W s o d skip 0 s
  | omit {n : Nat} {r : X} (p : Probe W s o d skip n r) (k : (n:Int)=skip) :
    Probe W s o d skip (n+1) r
  | take {n : Nat} {r : X} (p : Probe W s o d skip n r) (k : (n:Int)≠skip)
      (l : n≤5) (f : W.board r (walk o d n)=free) (z : miss W r o d n) :
    Probe W s o d skip (n+1) (W.next r (walk o d n))

/-- A true reply to a black move at x, in the given direction, witnessed
    by one of these ordered tests (at most five actual black moves). -/
def answers (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  ∃ o, frame S o d ∧ empty8 (W.board s) o d ∧
   ∃ k : Int, 0≤k ∧ k≤5 ∧ ∃ n : Nat, n≤5 ∧ (n:Int)≠k ∧ x=walk o d n ∧
    ∃ r, Probe W s o d k n r ∧ W.board r x=free ∧ ¬miss W r o d n

#print axioms cannot
end Threats.Test

