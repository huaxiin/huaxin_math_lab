import LinksLower

namespace SevenHall
open SevenUpper

/-- A live goal whose every vacant cell lies in the proposed set of cells. -/
def fits (m b s e : Nat) : Bool :=
  b &&& e == 0 && e &&& (m ||| b ||| s) == e

def fitting (h m b s : Nat) : List Nat :=
  (classes h).filterMap (fun ds => ds.find? (fits m b s))

def roomList (h s : Nat) : List (Pt h) :=
  (List.finRange (4*h)).filter (fun p => s &&& cellBit p != 0)

/-- Any proposed cell set yields a necessary inequality for a pairing.
For each class choose one live goal with all vacant cells in that set. -/
def hallOK (h m b s : Nat) : Bool :=
  decide (2*(fitting h m b s).length ≤ (roomList h s).length)

theorem partialCover_hallOK {h m b s : Nat} (st : Static h)
    (c : PartialCover h m b) : hallOK h m b s = true := by
  obtain ⟨inGoals,ind⟩ := st
  have sep : (fitting h m b s).Pairwise (Separate h) := by
    apply List.pairwise_filterMap.mpr
    apply ind.imp
    intro a d distinct e he g hg
    exact distinct e (List.mem_of_find?_eq_some he) g (List.mem_of_find?_eq_some hg)
  have spec : ∀ e ∈ fitting h m b s, e ∈ goals h ∧
      b &&& e = 0 ∧ e &&& (m ||| b ||| s) = e := by
    intro e he
    obtain ⟨ds,dsMem,hfound⟩ := List.mem_filterMap.mp he
    have yes := List.find?_some (p := fits m b s) hfound
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at yes
    exact ⟨inGoals ds dsMem e (List.mem_of_find?_eq_some hfound),yes⟩
  apply decide_eq_true
  apply hallBound c _ _ sep (fun e he => ⟨(spec e he).1,(spec e he).2.1⟩)
  intro e he p hp hit
  have emp : (m ||| b) &&& cellBit p = 0 := by simpa [free] using hp
  have inRoom : s &&& cellBit p ≠ 0 := by
    intro outside
    have z := congrArg (fun a => a &&& cellBit p) (spec e he).2.2
    simp only [Nat.and_assoc,Nat.and_or_distrib_right,emp,outside,Nat.zero_or,Nat.and_zero] at z
    exact hit z.symm
  simp [roomList,inRoom]

end SevenHall

