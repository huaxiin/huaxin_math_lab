import WindowTransfer
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x y z : Square} {g : List Square}

variable {X : Type}

/-- States may include the entire history. Keep just reachable states.
    The transition is used only on legal attacks. -/
structure Guard (X : Type) where
  board : X → Board Square
  next : X → Square → X
  finite : ∀ s, bounded (board s)
  safe : ∀ s, ¬loss lines (board s)
  legal : ∀ s x, board s x=free → Turn (board s) x (board (next s x))

/-- A new table may be announced between episodes. -/
structure Choose (X : Type) where
  table : X → Table
  kind : X → Bool
  ok : ∀ s, allows (fun _ => True) (table s) (kind s)

def breaks (W : Guard X) (p : Table) (pure : Bool) (s : X) (x : Square) :=
  quiet p pure x (W.board s) ∧ ¬New (W.board s) (W.board (W.next s x)) (p.tip x)

inductive Episode (W : Guard X) (p : Table) (pure : Bool) :
    X → X → Nat → Prop where
  | hit (s : X) (x : Square) (u : W.board s x=free)
      (D : breaks W p pure s x) : Episode W p pure s (W.next s x) 1
  | more {s y : X} {m : Nat} (x : Square) (u : W.board s x=free)
      (D : ¬breaks W p pure s x) (e : Episode W p pure (W.next s x) y m) :
        Episode W p pure s y (m+1)

variable {a b : Int} {s : X} {G : List Square}

theorem ruledOut (W : Guard X) (s : X) : ¬winTwo a b (W.board s) := by
  rintro ⟨x,_,e,k⟩
  obtain ⟨y,_,f,j⟩ := k _ (W.legal s x e)
  obtain ⟨g,l,m⟩ := j _ (W.legal (W.next s x) y f)
  exact W.safe _ ⟨g,l.1,m⟩

theorem forceEpisode (W : Guard X) (k : Challenge p pure a b G n (W.board s)) :
    ∃ y m, 1≤m ∧ m≤n ∧ Episode W p pure s y m := by
  generalize h : W.board s=q at k
  induction k generalizing s with
  | done w => exact (ruledOut W s (h.symm ▸ w)).elim
  | go x _ f _ ih =>
    have e : W.board s x=free := h.symm ▸ f
    by_cases j : breaks W p pure s x
    · exact ⟨_,1,by decide,by omega,.hit s x e j⟩
    subst_vars
    obtain ⟨y,m,u,v,z⟩ := ih _ (W.legal s x e) (fun i => j i.2) (s:=W.next s x) rfl
    exact ⟨y,m+1,by omega,by omega,.more x e j z⟩

def blockOf (W : Guard X) (A : Choose X) (s y : X) :=
  ∃ m, 1≤m ∧ m≤5 ∧ Episode W (A.table s) (A.kind s) s y m

theorem oneBlock (W : Guard X) (A : Choose X) (s : X) : ∃ y, blockOf W A s y := by
  obtain ⟨_,_,j⟩ := freshFive (W.finite s) _ _ (A.ok s)
  exact forceEpisode W j

/-- Consecutive finite segments of a single legal play. Each has one
    actual departure at its last move. Their lengths are between 1 and 5. -/
theorem many (W : Guard X) (A : Choose X) (s : X) :
    ∃ f : Nat → X, f 0=s ∧ ∀ n, blockOf W A (f n) (f (n+1)) := by
  let go := fun z => Classical.choose (oneBlock W A z)
  let f : Nat → X := Nat.rec s (fun _ z => go z)
  exact ⟨f,rfl,fun n => Classical.choose_spec (oneBlock W A (f n))⟩

#print axioms many
end Threats.Speed

