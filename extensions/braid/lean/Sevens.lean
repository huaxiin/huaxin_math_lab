module
public import Geometry

@[expose] public section
/-! Exactly which ordinary vertical sevens fail the subset test?
This is a statement about the 34 targets, not an attack on White. -/
namespace Braid
open Contacts

theorem hit_iff {xs} : hit xs = true ↔ Covered xs := by
  refine ⟨hit_sound,?_⟩
  rintro ⟨t,e,he,sub⟩
  have nz : 0 ∉ targets := by decide
  have someBit : ∃ i, Has e i := by
    apply Classical.byContradiction
    intro n
    have z := sub_zero (e:=e) fun i hi => False.elim (n ⟨i,hi⟩)
    exact nz (z ▸ he)
  obtain ⟨i,hi⟩ := someBit
  obtain ⟨p,hp,tp,_⟩ := sub i hi
  apply List.any_eq_true.mpr
  refine ⟨p,hp,?_⟩
  rw [tp]
  exact White.fit_iff.mpr ⟨e,he,fun j hj => has_fragment.mpr (sub j hj)⟩

def seven (p : Point) : List Point := (List.range 7).map (step p .vertical)

theorem mem_seven {q p} :
    q ∈ seven p ↔ ∃ i < 7, step p .vertical i = q := by
  simp [seven]

theorem seven_periodic {p} (h : Covered (seven p)) (v : Point) :
    Covered (seven (shift v p)) := by
  obtain ⟨t,e,he,k⟩ := h
  refine ⟨moveTile v t,e,he,fun i hi => ?_⟩
  obtain ⟨q,hq,r,s⟩ := k i hi
  refine ⟨shift v q,?_,by rw [tile_shift,r],by rw [cell_shift,s]⟩
  obtain ⟨j,hj,rfl⟩ := mem_seven.mp hq
  exact mem_seven.mpr ⟨j,hj,step_shift _ _ _ _⟩

def missing (x y : Nat) : Bool :=
  if x < 2 then y == 1 || y == 5 else
  if x < 4 then y == 1 || y == 6 else
  if x < 6 then y == 1 || y == 5 else y == 0 || y == 5

def gap (p : Point) := missing (p.1 % 8).toNat (p.2 % 9).toNat

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem seven_table : ((List.range 8).all fun x =>
    (List.range 9).all fun y =>
       hit (seven (x,y)) == !(missing x y)) = true := by decide +kernel

theorem seven_iff (p : Point) : Covered (seven p) ↔ gap p = false := by
  let x := (p.1 % 8).toNat
  let y := (p.2 % 9).toNat
  have hx : x ∈ List.range 8 := List.mem_range.mpr (by unfold x; omega)
  have hy : y ∈ List.range 9 := List.mem_range.mpr (by unfold y; omega)
  have h := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp seven_table x hx) y hy)
  have eq : shift (p.1/8,p.2/9) (x,y) = p := by
    apply Prod.ext <;> simp only [shift,x,y] <;> omega
  have inv : shift (-(p.1/8),-(p.2/9)) p = ((x : Int),(y : Int)) := by
    apply Prod.ext <;> simp only [shift,x,y] <;> omega
  have iff : Covered (seven (x,y)) ↔ gap p = false := by
    rw [← hit_iff,h]
    change (!missing x y) = true ↔ missing x y = false
    cases missing x y <;> decide
  constructor
  · intro a
    exact iff.mp (inv ▸ seven_periodic a (-(p.1/8),-(p.2/9)))
  · intro a
    exact eq ▸ seven_periodic (iff.mpr a) (p.1/8,p.2/9)

def residues : List Point :=
  (List.range 8).flatMap fun (x : Nat) => (List.range 9).map fun (y : Nat) => (↑x,↑y)

theorem count_gaps : residues.length = 72 ∧ (residues.filter gap).length = 16 := by
  decide +kernel

#print axioms seven_iff
end Braid
