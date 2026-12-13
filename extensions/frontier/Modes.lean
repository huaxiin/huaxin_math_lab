import Scene
import Taken
import Stopped4
import Stopped5

namespace Outside

def playWhite (F : Goals) (w : Nat) := F.filter fun e => !(e.testBit w)
def playBlack (F : Goals) (b : Nat) := F.map (fun e => dec e b)

def FirstWhite (F : Goals) : Prop := ∃ w, Safe (playWhite F w)
def EqualResults (F G : Goals) : Prop :=
  (Safe F ↔ Safe G) ∧ (FirstWhite F ↔ FirstWhite G)

theorem Safe.first {F : Goals} (d : Safe F) : FirstWhite F := by
  refine ⟨0,d.weaken ?_⟩
  intro e h
  exact ⟨e,(List.mem_filter.mp h).1,sub_refl e⟩

def frozenW (k : Nat) := playWhite (scene k) (4*k+2)
def frozenB (k : Nat) := playBlack (scene k) (4*k+2)

theorem fw4 : Safe (frozenW 4) := short.weaken (covers (by decide +kernel))
theorem fw5 : Safe (frozenW 5) := Taken.good28.weaken (covers (by decide +kernel))

theorem fb4 : ¬ Safe (frozenB 4) :=
  fun h => single h 15 (by decide +kernel)
theorem fb5 : ¬ Safe (frozenB 5) :=
  fun h => single h 19 (by decide +kernel)

theorem wb4 : FirstWhite (frozenB 4) :=
  ⟨15,Stopped4.good2.weaken (covers (by decide +kernel))⟩
theorem wb5 : FirstWhite (frozenB 5) :=
  ⟨19,Stopped5.good5.weaken (covers (by decide +kernel))⟩

theorem agreeW : EqualResults (frozenW 4) (frozenW 5) :=
  ⟨iff_of_true fw4 fw5,iff_of_true fw4.first fw5.first⟩
theorem agreeB : EqualResults (frozenB 4) (frozenB 5) :=
  ⟨iff_of_false fb4 fb5,iff_of_true wb4 wb5⟩

theorem different : ¬EqualResults (scene 4) (scene 5) :=
  fun h => longer (h.1.mp short)

/-- Even both possible players to move after each completion
    fail to determine the result with the site still available. -/
theorem counterexample :
    EqualResults (frozenW 4) (frozenW 5) ∧
    EqualResults (frozenB 4) (frozenB 5) ∧
    Safe (scene 4) ∧ ¬Safe (scene 5) ∧
    FirstWhite (scene 4) ∧ FirstWhite (scene 5) :=
  ⟨agreeW,agreeB,short,longer,short.first,22,fw5⟩

#print axioms counterexample
end Outside

