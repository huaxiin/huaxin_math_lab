import Seam
import Witness

namespace StripBook.Higher
/- These are the only additional finite games required by the 14-row end. -/
def extra : List Family :=
  input (include_str "set1.goals") ++
  input (include_str "set2.goals") ++
  input (include_str "set3.goals") ++
  input (include_str "assist.goals") ++
  input (include_str "links5.goals") ++
  input (include_str "ten.goals") ++
  input (include_str "last14.goals")

def components := bases ++ extra
def advice14 := readLines (include_str "cuts14.dat")
def lastClaim := (parse (advice14.reverse.headD [])).1

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem size : components.length = 663 := by native_decide
theorem checked : valid lastClaim components advice14 = true := by native_decide

/-- Verify the final family against the actual geometry of an end block.
    Neither the names of the files nor a claimed height in an input file
    determine the statement. -/
def covered (F G : Family) : Bool :=
  F.all fun g => G.any fun u => u.all fun i => g.contains i

theorem weaker {F G : Family} (h : covered F G = true) (w : Wins G) : Wins F := by
  obtain ⟨I,c⟩ := w
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  unfold covered at h
  have e := List.all_eq_true.mp h g hg
  obtain ⟨u,hu,k⟩ := List.any_eq_true.mp e
  exact c.safe p hp ⟨u,hu,fun i hi => t i (by simpa using List.all_eq_true.mp k i hi)⟩

theorem same : covered (endBlock 14) lastClaim = true := by native_decide

theorem cap14 (a : All components) : Wins (endBlock 14) :=
  weaker same (sound checked a)

theorem finite28 (a : All components) : Wins (tile 28) :=
  glue (m := 14) (n := 14) (cap14 a) (cap14 a)

theorem ordinary28 (a : All components) : RealDefense 28 := finish (finite28 a)

theorem ordinaryUpTo28 (a : All components) (h : Nat) (le : h ≤ 28) : RealDefense h :=
  finish (down le (finite28 a))

#print axioms bounded
#print axioms cap14
#print axioms ordinaryUpTo28
end StripBook.Higher

