import Grid
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation

/-- An arrow points to one of the eight neighbours. -/
def unit (x y : Square) : Prop :=
  x ≠ y ∧ x.1-1 ≤ y.1 ∧ y.1 ≤ x.1+1 ∧ x.2-1 ≤ y.2 ∧ y.2 ≤ x.2+1

/-- A proposed table need not be reciprocal, or injective. -/
structure Table where
  tip : Square → Square
  arm : Square → Dir
  step : ∀ x, unit x (tip x)
  inline : ∀ x, coord (arm x) x = coord (arm x) (tip x)

def onRay (p : Table) (x z : Square) := coord (p.arm x) x = coord (p.arm x) z
def cross (p : Table) (d : Dir) (x : Square) := p.arm x ≠ d

/-- The coordinate parallel to the attacked line. -/
def along : Dir → Square → Int
 | .hori, z => z.1
 | .vert, z => z.2
 | .up, z => z.1+z.2
 | .down, z => z.1-z.2

def low (d : Dir) (x y : Square) :=
  coord d x - 1 ≤ coord d y ∧ coord d y ≤ coord d x + 1

variable {p : Table} {d : Dir} {x y : Square}

theorem outside (h : cross p d x) : coord d x ≠ coord d (p.tip x) :=
  fun e => (p.step x).1 (pointByTwo _ _ h (p.inline x) e)

theorem unique (d : Dir) {x y : Square}
    (h : coord d x = coord d y) (v : along d x = along d y) : x=y := by
  cases d <;> simp only [coord,along] at h v <;> apply Prod.ext <;> omega

theorem stepAlong (b : unit x y) (h : coord d x ≠ coord d y) :
    along d x - 1 ≤ along d y ∧ along d y ≤ along d x + 1 := by
  obtain ⟨_,w⟩ := b
  cases d <;> simp only [coord,along] at * <;> omega

/- A site two diagonal levels from the line cannot be on the
    assigned ray of a different point of that line with a high tip. -/
set_option maxHeartbeats 1400000 in
theorem lowerOfConflict (a : coord d x = coord d y) (b : x≠y) (hx : cross p d x)
    (u : cross p d y) (q : p.tip x ≠ p.tip y)
    (k : onRay p y (p.tip x)) : low d y (p.tip y) := by
  have o := outside hx
  have i := (p.step x).2
  have j := (p.step y).2
  have l := p.inline y
  have m := outside u
  unfold onRay at k
  have v : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    simp only [ne_eq,Prod.ext_iff] at b
    omega
  have w : (p.tip x).1 ≠ (p.tip y).1 ∨ (p.tip x).2 ≠ (p.tip y).2 := by
    simp only [ne_eq,Prod.ext_iff] at q
    omega
  generalize p.arm y = e at l k
  unfold low
  cases d <;> cases e <;> simp only [coord] at a o m l k ⊢ <;> omega

/- At the first level a collision makes the black point the midpoint
    of the two white replies. -/
set_option maxHeartbeats 1500000 in
theorem midpoint (a : coord d x = coord d y)
    (h : cross p d x) (u : cross p d y) (q : p.tip x ≠ p.tip y)
    (i : low d x (p.tip x)) (j : low d y (p.tip y))
    (k : onRay p y (p.tip x)) :
    along d (p.tip x) + along d (p.tip y) = 2 * along d y := by
  have l := p.inline y
  have m := outside u
  have n := outside h
  unfold onRay at k
  have w : (p.tip x).1 ≠ (p.tip y).1 ∨ (p.tip x).2 ≠ (p.tip y).2 := by
    simp only [ne_eq,Prod.ext_iff] at q
    omega
  generalize p.arm y = e at l k
  unfold low at i j
  cases d <;> cases e <;> simp only [coord,along] at a m n i j l k ⊢ <;> omega

#print axioms lowerOfConflict
#print axioms midpoint
end Threats.Arrow

