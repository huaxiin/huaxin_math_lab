import Telescope
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {R M : Square → Prop} {d : Dir} {x : Square} {p : Table}

theorem nonnegCost (s : Bool) (R : Square → Prop) (d : Dir) (x : Square) :
    0≤cost s R d x := by
  unfold cost charge
  split
  · cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> split <;> decide
  decide

theorem paidTwo (u : Closed (loss lines) I) (v : loadable I R d) (k : R x)
    (y : R (walk x d 2)) : cost false R d x=2 := by
  have a := checkFour u v k
  unfold valid at a
  have e := clearGap u v _ _ y
  unfold cost charge
  rw [ite_eq_left k]
  simp only [Bool.false_eq_true,ite_false]
  rw [ite_eq_left (by omega)]

def noTip (p : Table) (M : Square → Prop) (x : Square) :=
  ¬ incoming p M .up x ∧ ¬ incoming p M .down x

def absent (M : Square → Prop) (d : Dir) (x : Square) :=
  M (walk x d (-1)) ∧ M (walk x d 1)

theorem noAlong (w : slash d) (n : noTip p M x) :
    ¬incoming p M d x ∧ ¬incoming p M (across d) x := by
  rcases w with rfl | rfl
  · exact n
  exact ⟨n.2,n.1⟩

theorem nextOver (u : Closed (loss lines) I) (v : committed I M p false) (w : slash d)
    (n : noTip p M x) (i : Int) (m : M (walk x d i)) (k : retain p M d (walk x d i)) :
    (retain p M d (walk x d (i+1)) ∧ i+1≠0) ∨ (retain p M d (walk x d (i-1)) ∧ i-1≠0) := by
  let y := walk x d i
  have arm : p.arm y=d := Classical.byContradiction fun f => k.1 ⟨m,f⟩
  have f := dest u v m
  have r : coord (p.arm y) y=coord (p.arm y) (p.tip y) := p.inline _
  change retain p M (p.arm y) (p.tip y) at f
  rw [arm] at r f
  have a : p.tip y ≠ x := fun e => (noAlong w n).1 ⟨y,m,e,arm⟩
  have s (j : Int) (e : p.tip y=walk x d j) :
      retain p M d (walk x d j) ∧ j≠0 := by
    refine ⟨e ▸ f,?_⟩
    intro t
    subst j
    exact a (by simpa using e)
  rcases near (lane x d) i _ (p.step y) (r.symm.trans (same (lane x d) i)) with b|b
  · exact .inl (s (i+1) b)
  exact .inr (s (i-1) b)

theorem paidMissing (u : Closed (loss lines) I) (v : committed I M p false) (w : slash d)
    (n : noTip p M x) (b : ¬M x) (m : absent M d x) :
    cost true (retain p M d) d x=1 := by
  let R := retain p M d
  have r : R x := ⟨fun k => b k.1,fun k => (noAlong w n).2 k.2⟩
  have l : loadable I R d := loaded u v d
  have c := checkFour u l r
  unfold valid at c
  have first (e : behind R d x=1) : leftGap R d x=1 := by
    have a := (back u l x).2.2.1
    rw [e] at a
    rcases nextOver u v w n (-1) m.1 a with z|z
    · exact False.elim (z.2 rfl)
    have := clearGap u l x (-1-1) z.1
    omega
  have last (e : ahead R d x=1) : rightGap R d x=1 := by
    have a := (forth u l x).2.2.1
    rw [e] at a
    rcases nextOver u v w n 1 m.2 a with z|z
    · have := clearGap u l x 2 z.1
      omega
    exact False.elim (z.2 rfl)
  change cost true R d x=1
  unfold cost charge
  rw [ite_eq_left r]
  simp only [ite_true]
  by_cases h : behind R d x=1
  · rw [ite_eq_left (.inr (.inl ⟨first h,h⟩))]
  by_cases k : ahead R d x=1
  · rw [ite_eq_left (.inr (.inr ⟨k,last k⟩))]
  rw [ite_eq_left (.inl ⟨by omega,by omega⟩)]

#print axioms paidTwo
#print axioms paidMissing
end Threats.Density

