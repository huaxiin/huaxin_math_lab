import FourPairs
import Locality

open Relay
namespace Threats.Correlation
def axes (A : Square → Prop) := ∃ d : Dir, ∃ k : Int, A = (fun p => coord d p = k)

theorem linearAxes : linearFamily axes := by
  rintro _ ⟨d,k,rfl⟩ _ ⟨e,h,rfl⟩ ne i j v w z y
  have r : d≠e := by
    intro q
    subst e
    have u : k=h := v.symm.trans w
    exact ne (by rw [u])
  exact pointByTwo _ _ r (v.trans z.symm) (w.trans y.symm)

/-- Even after any three specified pairs of windows are exempted,
    an obstruction invisible on individual game lines occurs. -/
theorem hiddenSeven {bad : Board Square → Prop} {I : Board Square → Prop}
    (c : Closed bad I) (a b : Int) (g : defendedHere I a b)
    (banned : List (Nat × Nat)) (few : banned.length ≤ 3) :
    ∃ k l : Nat, k < 100 ∧ l < 100 ∧ k≠l ∧ (k,l) ∉ banned ∧ (l,k) ∉ banned ∧
      (∃ x, meet (deck a b k) (deck a b l) x) ∧
      ∃ t, Joint I (deck a b k) (deck a b l) t ∧ hidden I axes t := by
  obtain ⟨k,l,u,v,n,q,r,⟨x,m⟩,t,j⟩ := fourPairs c a b g banned few
  let A := fun p => coord (direction k) p = coord (direction k) x
  let B := fun p => coord (direction l) p = coord (direction l) x
  have sk : sits (deck a b k) A := fun i w => same a b k i x w m.1
  have sl : sits (deck a b l) B := fun i w => same a b l i x w m.2.1
  have ne : A≠B := by
    intro e
    obtain ⟨i,y,ig,yg,w,_⟩ := twoCritical c (g k u)
    have d : direction k ≠ direction l := fun z =>
      n (uniqueIndex a b k l x m.1 m.2.1 z)
    have bi : B i := e ▸ sk i ig
    have by' : B y := e ▸ sk y yg
    exact w (pointByTwo _ _ d (same a b k i y ig yg) (bi.trans by'.symm))
  exact ⟨k,l,u,v,n,q,r,⟨x,m⟩,t,j,trace linearAxes ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ne sk sl m j⟩

theorem requiresCrossing {I : Board Square → Prop} (c : Closed (loss lines) I) :
    ¬ separates I axes := by
  intro s
  have g : defendedHere I 0 0 := fun k _ p hp t => c.safe p hp ⟨_,deckSeven _ _ k,t⟩
  obtain ⟨_,_,_,_,_,_,_,_,t,_,h⟩ := hiddenSeven c 0 0 g [] (by decide)
  exact s t h

theorem noSingleLineProof (D : Pattern Square → Prop)
    (locality : ∀ t, D t → ∃ A, axes A ∧ sits t.scope A) :
    ¬ Closed (loss lines) (Avoid D) :=
  fun c => requiresCrossing c (separatesAvoid locality)

theorem noLineCertificate (D : Pattern Square → Prop)
    (locality : ∀ t, D t → ∃ A, axes A ∧ sits t.scope A)
    (goals : ∀ g, lines g → D (goal g))
    (inhab : ∀ t, D t → occupied t) : ¬ ClosedUnder D := by
  intro k
  refine noSingleLineProof D locality ⟨atStart.mpr inhab,?_,sufficesClose k⟩
  intro p v
  apply initial.mp
  rintro t ⟨g,h,rfl⟩
  exact v _ (goals _ h)

#print axioms hiddenSeven
#print axioms requiresCrossing
#print axioms noSingleLineProof
#print axioms noLineCertificate
end Threats.Correlation

