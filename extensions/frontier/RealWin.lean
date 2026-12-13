import Frame

namespace Outside.Real
set_option maxHeartbeats 10000000

def f1 := turn F 17 22
def g1 := turn G 22 17

theorem p1 : raceCheck F G 17 23 [22] pressure = true := by decide +kernel
theorem p2 : raceCheck f1 g1 16 23 [15,18,19] [([],18,15,19)] = true := by
  decide +kernel
theorem a15 : raceCheck (turn f1 16 15) (turn g1 15 16) 9 23 [] reply15 = true := by
  decide +kernel
theorem a18 : raceCheck (turn f1 16 18) (turn g1 18 16) 13 23 [] reply18 = true := by
  decide +kernel
theorem a19 : blast (turn f1 16 19) (turn g1 19 16)
    [([(12,8),(14,11)],15,13,18)] = true := by
  decide +kernel

theorem attack : Race F G := by
  apply raceWin p1
  intro w e
  have z : w = 22 := by simpa using e
  subst w
  apply raceWin p2
  intro v g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl | rfl | rfl
  · exact raceWin a15 (by simp)
  · exact raceWin a18 (by simp)
  · exact blastWins a19

theorem safeWhite : Safe G := byPairs (P:=[(2,6)]) (by decide +kernel)
theorem noTargets : Safe [] := byPairs (P:=[]) (by decide +kernel)
theorem fitNil (a : Nat) : Fits [] a := by simp [Fits]
theorem base : Safe H := Core4.good180.weaken (covers (by decide +kernel))

theorem aWin : Forces true (openMask false) (real false 2) (real false 1) := by
  rw [actualA.1,actualA.2,shape.2.2.2.2.2.2.2.2.1]
  exact attack.wins fitF

theorem bDraw : DrawEither (openMask true) (real true 2) (real true 1) := by
  rw [actualB.1,actualB.2,shape.2.2.2.2.2.2.2.2.2]
  exact noWinner fitH (fitNil B) base noTargets

/-- Fix the same physical hole p in advance. Black's opportunity to
    win with the larger open rectangle is then indistinguishable. -/
def fillW (a : Nat) (f g : Goals) (i : Nat) : Prop :=
  DrawEither (dec a i) (playWhite f i) (playBlack g i)

def fillB (a : Nat) (f g : Goals) (i : Nat) : Prop :=
  Forces true (dec a i) (playBlack f i) (playWhite g i) ∧
  Draw (dec a i) (playWhite g i) (playBlack f i)

theorem afterWhite :
    fillW A F G 22 ∧ fillW B H [] 18 := by
  constructor
  · apply noWinner (fitsWhite fitF 22) (fitsBlack fitG 22)
    · exact Taken.good28.weaken (covers (by decide +kernel))
    · exact byPairs (P:=[(2,6)]) (by decide +kernel)
  · exact noWinner (fitsWhite fitH 18) (fitsBlack (fitNil B) 18)
      (base.weaken (covers (by decide +kernel))) noTargets

theorem afterBlack :
    fillB A F G 22 ∧ fillB B H [] 18 := by
  constructor
  · constructor
    · exact Race.wins (fitsBlack fitF 22) (.final (b:=19) (by decide +kernel) (by decide +kernel))
    · refine ⟨noForce (fitsWhite fitG 22) ?_, noForce (fitsBlack fitF 22) ?_⟩
      · exact byPairs (P:=[]) (by decide +kernel)
      · exact ⟨19,Stopped5.good5.weaken (covers (by decide +kernel))⟩
  · constructor
    · exact Race.wins (fitsBlack fitH 18) (.final (b:=15) (by decide +kernel) (by decide +kernel))
    · exact ⟨noForce (fitNil (dec B 18)) noTargets,
          noForce (fitsBlack fitH 18) ⟨15,Stopped4.good2.weaken (covers (by decide +kernel))⟩⟩

theorem whiteStarts : Draw A G F :=
  ⟨noForce fitG safeWhite,noForce fitF ⟨22,Taken.good28.weaken (covers (by decide +kernel))⟩⟩

theorem ordinary :
    Forces true (openMask false) (real false 2) (real false 1) ∧
    DrawEither (openMask true) (real true 2) (real true 1) ∧
    Draw A G F ∧
    (fillW A F G 22 ∧ fillW B H [] 18) ∧
    (fillB A F G 22 ∧ fillB B H [] 18) :=
  ⟨aWin,bDraw,whiteStarts,afterWhite,afterBlack⟩
#print axioms ordinary
end Outside.Real

