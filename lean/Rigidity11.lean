import LinksLower

/-! The earliest pairing on the four-column, eleven-row board.
    Uses the same goals, bitmasks and partial-pairing predicate as the paper.
    Cell identifiers are 4 * row + column, starting with the bottom row. -/
namespace SevenRigidity
open SevenUpper SevenHall

/-- Every live horizontal and diagonal goal, and one representative for each
    column with at least one live seven-window. -/
def liveClasses (b : Nat) : Nat := (reps 11 b).length

/-- The four images of cells 16,23,25 under the two board reflections.
    In each list the cells are sorted in row-major order. -/
def fourMasks : List Nat :=
  [[16,23,25], [17,23,24], [18,20,27], [19,20,26]].map mask

theorem empty_count : liveClasses 0 = 31 := by decide

theorem one_bound : ∀ a : Fin 44, 27 ≤ liveClasses (mask [a]) := by
  native_decide

theorem two_bound : ∀ a b : Fin 44, a < b → 23 ≤ liveClasses (mask [a,b]) := by
  native_decide

/-- With three stones the geometric count is at least 19. Its equality
    cases are exactly the four masks in the statement, independent of the
    attacker's stones. One need only enumerate increasing triples. -/
theorem three_classification : ∀ a b c : Fin 44, a < b → b < c →
    let w := mask [a,b,c]
    19 ≤ liveClasses w ∧ (liveClasses w ≤ 19 ↔ w ∈ fourMasks) := by
  native_decide

/-- The abstract counting lemma from the original proof package bridges the
    geometric count and every protective pairing, including partial pairings. -/
theorem cover_bound {m b : Nat} (h : PartialCover 11 m b) :
    2 * liveClasses b ≤ (freeList 11 m b).length := by
  have cert := partialCover_capacity static11 h
  simp only [capacity, Bool.and_eq_true, decide_eq_true_eq] at cert
  exact cert.1

/-- Any partial cover with at most 38 free cells and three different white
    stones (listed in increasing order) has one of the four white masks. -/
theorem three_cover_rigid {m : Nat} {a b c : Fin 44} (ab : a < b) (bc : b < c)
    (freeSlots : (freeList 11 m (mask [a,b,c])).length ≤ 38)
    (cover : PartialCover 11 m (mask [a,b,c])) : mask [a,b,c] ∈ fourMasks := by
  have budget := cover_bound cover
  have sharp := three_classification a b c ab bc
  exact sharp.2.mp (by omega)

#print axioms empty_count
#print axioms one_bound
#print axioms two_bound
#print axioms three_classification
#print axioms three_cover_rigid
end SevenRigidity
