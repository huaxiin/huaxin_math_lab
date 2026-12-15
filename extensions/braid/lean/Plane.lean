module
public import Strategy
public import Sevens
public import Openings
public section

namespace Braid

/-- Infinite play on ℤ². The first response on a completely fresh tile
is the prescribed one. Later replies stay in the tile whenever possible. -/
theorem braid_defense : ∃ f : Policy, Defends f := lift_to_plane openings

/-- A statement with the four lengths and directions written out. A policy
depends on the two finite histories and the current Black move. -/
theorem plane_7_8_7_7 :
    ∃ f : Policy, ∀ B W, Reach f B W → ∀ x, Free B W x →
      Free (x::B) W (f B W x) ∧
      ∀ a b : Int,
        (¬ ∀ i : Nat, i < 7 → (a+i,b) ∈ x::B) ∧
        (¬ ∀ i : Nat, i < 8 → (a,b+i) ∈ x::B) ∧
        (¬ ∀ i : Nat, i < 7 → (a+i,b+i) ∈ x::B) ∧
        (¬ ∀ i : Nat, i < 7 → (a+i,b-i) ∈ x::B) := by
  obtain ⟨f,h⟩ := braid_defense
  refine ⟨f,fun B W r x hx => ?_⟩
  obtain ⟨u,legal,_⟩ := h B W r x hx
  exact ⟨legal,fun a b =>
    ⟨u (a,b) .horizontal,u (a,b) .vertical,u (a,b) .rising,u (a,b) .falling⟩⟩

/-- The same strategy also blocks the 56 vertical-seven residues
containing one of the targets. There is no converse about winning. -/
theorem additional_sevens :
    ∃ f : Policy, Defends f ∧ ∀ B W, Reach f B W → ∀ x, Free B W x →
      ∀ p, gap p = false → ¬ ∀ i : Nat, i < 7 → step p .vertical i ∈ x::B := by
  obtain ⟨f,defense,inv⟩ := policy openings
  refine ⟨f,defense,fun _ _ r _ hx p hp win => ?_⟩
  apply (inv _ _ (.next r hx)).blocks ((seven_iff p).mpr hp)
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_seven.mp hq
  exact win j hj

#print axioms plane_7_8_7_7
#print axioms additional_sevens
end Braid
