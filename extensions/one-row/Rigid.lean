import Characterization
open Relay Relay.Mark
namespace StripBook.Higher.Jagged

/-- Both forbidden enlargements have short witnesses among the 56 attacks. -/
theorem bannedR (x : Wins (localTile ++ (shortGoals ++ [[3,8]]))) : False :=
  cannot (i:=3) (h:=shortGoals ++ [[3,8]]) table (by decide +kernel) (lower.refl _) x

theorem bannedD (x : Wins (localTile ++ (shortGoals ++ [[0,4]]))) : False :=
  cannot (i:=19) (h:=shortGoals ++ [[0,4]]) table (by decide +kernel) (lower.refl _) x

theorem ban {F : Family} (x : Wins (localTile ++ F)) (h : lower shortGoals F) :
    (¬ lower [[3,8]] F) ∧ (¬ lower [[0,4]] F) := by
  constructor
  · intro t
    exact bannedR (substEnd (m:=5) x (h.append t))
  intro t
  exact bannedD (substEnd (m:=5) x (h.append t))

theorem mirroredBan {F : Family} (x : Wins (localTile ++ F)) (h : lower other F) :
    (¬ lower [[5,2]] F) ∧ (¬ lower [[0,1]] F) := by
  constructor
  · intro t
    apply bannedR
    apply turnWin (m:=5)
    apply substEnd (m:=5) x
    exact lower.trans (show lower (turn (shortGoals ++ [[3,8]])) (other ++ [[5,2]]) from by unfold lower; decide +kernel) (h.append t)
  intro t
  apply bannedD
  apply turnWin (m:=5)
  apply substEnd (m:=5) x
  exact lower.trans (show lower (turn (shortGoals ++ [[0,4]])) (other ++ [[0,1]]) from by unfold lower; decide +kernel) (h.append t)

theorem requiredLeft {F G H : Family} {g : List Nat}
    (r : CoversRow F G H) (mem : g ∈ lines) (b : ¬ lower [lpart g] F)
    (d : ¬ lower [0::rpart g] G) : lower [[col g,4]] H := by
  rcases r.2 g mem with v|v|⟨_,v⟩|⟨v,_⟩|⟨_,v,_⟩
  · exact False.elim (b v)
  · exact False.elim (d (raised (p:=0) (q:=0) v))
  · exact v
  · exact False.elim (d v)
  · exact False.elim (d v)

theorem requiredRight {F G H : Family} {g : List Nat}
    (r : CoversRow F G H) (mem : g ∈ lines) (b : ¬ lower [rpart g] G)
    (d : ¬ lower [0::lpart g] F) : lower [[col g,5]] H := by
  rcases r.2 g mem with v|v|⟨v,_⟩|⟨_,v⟩|⟨v,_,_⟩
  · exact False.elim (d (raised (p:=0) (q:=0) v))
  · exact False.elim (b v)
  · exact False.elim (d v)
  · exact v
  · exact False.elim (d v)

def orientation (F G H : Family) :=
  lower shortGoals F ∧ lower other G ∧ lower [[1,4],[2,5]] H ∨
  lower other F ∧ lower shortGoals G ∧ lower [[2,4],[1,5]] H

theorem rigid {F G H : Family} (x : Wins (localTile ++ F)) (y : Wins (localTile ++ G))
    (z : Wins H) (r : CoversRow F G H) : orientation F G H := by
  rcases oneTransfer x y z r with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨u,v⟩ := ban x a
    obtain ⟨w,t⟩ := mirroredBan y b
    have c := requiredLeft (g:=[28,25,22,19]) r (by decide +kernel) u t
    have e := requiredRight (g:=[32,29,26,23]) r (by decide +kernel) w v
    exact .inl ⟨a,b,c.append e⟩
  obtain ⟨u,v⟩ := mirroredBan x a
  obtain ⟨w,t⟩ := ban y b
  have c := requiredLeft (g:=[16,21,26,31]) r (by decide +kernel) u t
  have e := requiredRight (g:=[20,25,30,35]) r (by decide +kernel) w v
  exact .inr ⟨a,b,c.append e⟩

theorem increase {F G H F' G' H' : Family}
    (u : lower F F') (v : lower G G') (w : lower H H')
    (r : CoversRow F G H) : CoversRow F' G' H' := by
  refine ⟨r.1.trans w,?_⟩
  intro g hg
  rcases r.2 g hg with a|a|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩
  · exact .inl (a.trans u)
  · exact .inr (.inl (a.trans v))
  · exact .inr (.inr (.inl ⟨a.trans u,b.trans w⟩))
  · exact .inr (.inr (.inr (.inl ⟨a.trans v,b.trans w⟩)))
  exact .inr (.inr (.inr (.inr ⟨a.trans u,b.trans v,c.trans w⟩)))

def middle (i j : Nat) : Family := [[0,1,2,3],[i,4],[j,5]]

theorem bothArrangements : CoversRow shortGoals other (middle 1 2) ∧
    CoversRow other shortGoals (middle 2 1) := by
  constructor
  · refine ⟨by unfold lower; decide,?_⟩
    intro g hg
    have ok : lines.all (covered shortGoals other (middle 1 2)) = true := by decide +kernel
    have v := List.all_eq_true.mp ok g hg
    simpa only [touches,lower,covered,Bool.or_eq_true,Bool.and_eq_true,or_assoc,and_assoc] using v
  refine ⟨by unfold lower; decide,?_⟩
  intro g hg
  have ok : lines.all (covered other shortGoals (middle 2 1)) = true := by decide +kernel
  have v := List.all_eq_true.mp ok g hg
  simpa only [touches,lower,covered,Bool.or_eq_true,Bool.and_eq_true,or_assoc,and_assoc] using v

/-- Characterization for each specified triple of locally defensible families,
    not just an existence result after optimization over them. -/
theorem exactCoverage {F G H : Family} (x : Wins (localTile ++ F)) (y : Wins (localTile ++ G))
    (z : Wins H) : CoversRow F G H ↔ lower [[0,1,2,3]] H ∧ orientation F G H := by
  constructor
  · exact fun r => ⟨r.1,rigid x y z r⟩
  rintro ⟨h,⟨u,v,w⟩|⟨u,v,w⟩⟩
  · exact increase u v (h.append w) bothArrangements.1
  exact increase u v (h.append w) bothArrangements.2

#print axioms exactCoverage
end StripBook.Higher.Jagged

