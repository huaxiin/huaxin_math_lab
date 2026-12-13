import Coverage
import InfinitePairs
open Relay Relay.Mark
namespace Threats.Band
open Rules Correlation Intervals

def good : Board Square → Prop := Avoid (forbidden 5 charts)
def real (L : List Square → Prop) (I : Board Square → Prop) :=
  I (fun _ => free) ∧ (∀ p, I p → ¬ loss L p) ∧
  ∀ p, I p → ∀ x, p x=free → ∃ q, I q ∧ Full p x q

theorem realDefense : real band good := by
  refine ⟨sevenSafe.empty,sevenSafe.safe,?_⟩
  intro p hp x e
  obtain ⟨q,v,t⟩ := sevenSafe.play p hp x e
  obtain ⟨r,k,h⟩ := realReply (p:=p) (r:=p) (fun _ => .inl rfl) t e
  refine ⟨r,?_,h⟩
  intro z d f
  apply v _ d
  intro i m
  rcases k i with a|a
  · simpa [a] using f i m
  exact False.elim ((f i m).1 a.2)

theorem bandLower {I : Board Square → Prop} (c : Closed (loss band) I) :
    ¬ separates I axes := by
  have test : defendedHere I 0 0 := by
    intro k w p hp f
    apply c.safe p hp
    refine ⟨_,⟨deckSeven 0 0 k,?_⟩,f⟩
    intro i m
    exact (boundDeck 0 0 k w i m).2.2
  obtain ⟨_,_,_,_,_,_,_,_,t,_,h⟩ := hiddenSeven c 0 0 test [] (by decide)
  exact fun s => s _ h

theorem onAxis (g : List Square) (h : lines g) : ∃ A, axes A ∧ sits g A := by
  rcases h with ⟨x,y,d,k,rfl⟩ | ⟨x,y,rfl⟩
  · rcases k with rfl|rfl|rfl
    · refine ⟨_,⟨.down,x+y,rfl⟩,?_⟩
      intro i m
      obtain ⟨j,_,_,rfl⟩ := indexOfPixel m
      simp only [coord]; omega
    · refine ⟨_,⟨.hori,y,rfl⟩,?_⟩
      intro i m
      obtain ⟨j,_,_,rfl⟩ := indexOfPixel m
      simp [coord]
    refine ⟨_,⟨.up,x-y,rfl⟩,?_⟩
    intro i m
    obtain ⟨j,_,_,rfl⟩ := indexOfPixel m
    simp only [coord]; omega
  refine ⟨_,⟨.vert,x,rfl⟩,?_⟩
  intro i m
  obtain ⟨j,_,_,rfl⟩ := indexOfPixel m
  rfl

theorem noPair : ¬ fixed band := by
  intro d
  obtain ⟨I,c,h⟩ := pairingSuffices d (fun g k => onAxis g k.1)
  exact bandLower c h

/-- The sharp observation bound for the full seven-row infinite strip.
    This counts the lines needed to witness impossible observations.
    It is not a bound on which lines a player may inspect. -/
theorem sharpSeven :
    (∃ I, real band I ∧ separates I twoAxes) ∧
    ¬ (∃ I, Closed (loss band) I ∧ separates I axes) :=
  ⟨⟨good,realDefense,resolution⟩,fun ⟨_,c,h⟩ => bandLower c h⟩

#print axioms realDefense
#print axioms noPair
#print axioms sharpSeven
end Threats.Band

