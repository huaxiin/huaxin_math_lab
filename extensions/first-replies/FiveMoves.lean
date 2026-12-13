import LiveSix
open Relay Relay.Mark
namespace Threats.Short
open Arrow Correlation

/-- Black may attack anywhere inside the 14 by 8 rectangle. A departure
    counted by this predicate has to be at one of the six nominated
    centre sites. The alternative guarantees a genuine seven within
    two more moves. A departure after the budget does not count. -/
inductive Challenge (p : Table) (pure : Bool) (a b : Int) (G : List Square) :
    Nat → Board Square → Prop where
  | done {n q} : winTwo a b q → Challenge p pure a b G n q
  | go {n q} (x : Square) (site : region a b x) (u : q x=free)
      (v : ∀ r, Turn q x r → ¬ departure p pure G q x r →
        Challenge p pure a b G n r) : Challenge p pure a b G (n+1) q

variable {p : Table} {a b : Int} {pure : Bool} {k n : Nat} {q : Board Square}

theorem interpret (u : k<38)
    (r : Press p pure (core a b k) (face k) n q) :
    Challenge p pure a b (core a b k) n q := by
  induction r with
  | last m => exact .done (forced a b k u _ m)
  | strike x t e _ ih => exact .go x (used a b k u p x t) e ih

theorem forceFive (p : Table) (a b : Int) (pure : Bool)
    (inj : pure=true → injectiveOn p (box a b))
    (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k, k<38 ∧ k ∉ skip ∧
      Challenge p pure a b (core a b k) 5 (fun _ => free) := by
  obtain ⟨k,u,q,z,m,e⟩ := hole p a b skip few
  obtain ⟨w,t⟩ := specs a b k
  refine ⟨k,u,q,interpret u
    (attackLine p pure (face k) _ z m 5 (by decide) w t (parallel a b k) e ?_)⟩
  intro h x l y r
  exact inj h x (bounded a b k u _ l) y (bounded a b k u _ r)

theorem arbitrary (p : Table) (a b : Int) :
    ∃ k, k<38 ∧ Challenge p false a b (core a b k) 5 (fun _ => free) := by
  obtain ⟨k,v,_,r⟩ := forceFive p a b false (by simp) [] (by decide)
  exact ⟨k,v,r⟩

theorem injective (p : Table) (a b : Int) (u : injectiveOn p (box a b)) :
    ∃ k, k<38 ∧ Challenge p true a b (core a b k) 5 (fun _ => free) := by
  obtain ⟨k,v,_,r⟩ := forceFive p a b true (fun _ => u) [] (by decide)
  exact ⟨k,v,r⟩

#print axioms forceFive
#print axioms arbitrary
#print axioms injective
end Threats.Short

