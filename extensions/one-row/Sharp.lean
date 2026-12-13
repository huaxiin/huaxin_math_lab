import Rigid
import FourCheck
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp

def X : Family :=
  [[1,5,9],[3,6,9],[2,7,12],[3,7,11,15],[4,8,12,16],[0,1],[0,3,8],[0,2,6,10]]
def Y := turn X

theorem fourWin : Wins (whole 4 ++ X) :=
  relax (by decide +kernel : easier (whole 4 ++ X) counterTable = true) response

theorem otherWin : Wins (whole 4 ++ Y) := by
  apply turnWin
  rw [show turn Y = X by decide +kernel]
  exact fourWin

theorem exampleCovers : CoversRow X Y paired := by
  refine ⟨by unfold lower; decide,?_⟩
  intro g hg
  have ok : lines.all (covered X Y paired) = true := by decide +kernel
  have v := List.all_eq_true.mp ok g hg
  simpa only [touches,lower,covered,Bool.or_eq_true,Bool.and_eq_true,or_assoc,and_assoc] using v

/-- Test r full rows on each side. The 36 crossing obligations themselves
    always refer to the same fixed six-row window on each side. -/
def sufficient (r : Nat) :=
  ∀ F G H : Family, Wins (whole r ++ F) → Wins (whole r ++ G) → Wins H →
    CoversRow F G H → Enough F G

theorem witness : Wins (whole 4 ++ X) ∧ Wins (whole 4 ++ Y) ∧ Wins paired ∧
    CoversRow X Y paired ∧ ¬ Enough X Y :=
  ⟨fourWin,otherWin,middlePair,exampleCovers,by unfold Enough lower; decide +kernel⟩

theorem localDown {r t : Nat} {F : Family} (le : r ≤ t)
    (w : Wins (whole t ++ F)) : Wins (whole r ++ F) := by
  have s : lower (whole r) (whole t) := by
    apply lower.iff.mpr
    intro g hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    exact ⟨bump k,List.mem_map.mpr ⟨k,subTile le hk,rfl⟩,fun _ h => h⟩
  exact relax (s.merge (lower.refl F)) w

theorem threshold (r : Nat) : sufficient r ↔ 5 ≤ r := by
  constructor
  · intro h
    by_cases hr : 5 ≤ r
    · exact hr
    exact False.elim (witness.2.2.2.2 (h X Y paired (localDown (by omega) fourWin)
      (localDown (by omega) otherWin) middlePair exampleCovers))
  intro hr F G H x y z w
  exact oneTransfer (firstFive hr x) (firstFive hr y) z w

#print axioms threshold
end StripBook.Higher.Jagged.Sharp

