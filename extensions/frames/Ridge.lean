import Balanced

namespace Balanced

def ridge (r : Nat) (z : Int) : Nat :=
  let t := z % (2*(r:Int)+1)
  (min t (2*(r:Int)-t)).toNat

theorem ridgeBound (r : Nat) : Bound (ridge r) r := by
  intro z
  simp only [ridge]
  omega

theorem ridgePeriod (r : Nat) : Period (ridge r) r := by
  intro z
  simp only [ridge]
  rw [← Int.add_emod_emod, Int.emod_self, Int.add_zero]

theorem stepMod {z k : Int} (p : 0 < k) :
    (z+1)%k = z%k+1 ∨ (z%k = k-1 ∧ (z+1)%k = 0) := by
  have a := Int.emod_nonneg z (by omega : k ≠ 0)
  have b := Int.emod_lt_of_pos z p
  have h : (z+1)%k = (z%k+1)%k := by
    rw [Int.emod_add_emod]
  by_cases q : z%k+1 < k
  · exact Or.inl (h.trans (Int.emod_eq_of_lt (by omega) q))
  · have l : z%k+1 = k := by omega
    right
    exact ⟨by omega,by rw [h,l,Int.emod_self]⟩

theorem ridgeStep (r : Nat) : UnitStep (ridge r) := by
  have adj : ∀ z, ridge r z ≤ ridge r (z+1)+1 ∧ ridge r (z+1) ≤ ridge r z + 1 := by
    intro z
    have c := stepMod (z:=z) (k:=2*(r:Int)+1) (by omega)
    simp only [ridge]
    omega
  intro z d u v
  have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl | rfl
  · have w := (adj (z+(-1))).2
    rw [show z+ -1 + 1 = z by omega] at w
    exact w
  · simp
  · exact (adj z).1

theorem ridgeCuts (r : Nat) : AllCuts (ridge r) r :=
  enough (ridgePeriod r) (ridgeStep r)

theorem ridgeZero (r : Nat) : ridge r 0 = 0 := by simp [ridge]; omega
theorem ridgeTop (r : Nat) : ridge r r = r := by
  simp only [ridge]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem inPeriod {r : Nat} (z : Int) (i : Nat) (m : i ≤ r) :
    ∃ n, z ≤ n ∧ n < z + 2*(r:Int) + 1 ∧ ridge r n = i := by
  let k := 2*(r:Int)+1
  have a := Int.emod_nonneg ((i:Int)-z) (by unfold k; omega : k ≠ 0)
  have b := Int.emod_lt_of_pos ((i:Int)-z) (by unfold k; omega : 0 < k)
  refine ⟨z+(((i:Int)-z)%k),by omega,by unfold k at *; omega,?_⟩
  have t : (z+(((i:Int)-z)%k))%k = i := by
    rw [Int.add_emod_emod,show z+((i:Int)-z)=(i:Int) by omega]
    exact Int.emod_eq_of_lt (by omega) (by unfold k; omega)
  simp only [ridge]
  unfold k at t
  rw [t]
  omega

#print axioms ridgeCuts
#print axioms inPeriod
end Balanced

