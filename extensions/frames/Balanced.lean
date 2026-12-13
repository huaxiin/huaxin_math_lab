import Init

/- The empty rectangle has columns 0 through r. The nearest a(y)
   points on the left and r-a(y) points on the right are black.
   A left point at distance i and a right point at distance r+1-i
   differ in column by exactly k = 2*r+1. -/
namespace Balanced
abbrev Row := Int → Nat

def Bound (a : Row) (r : Nat) := ∀ z : Int, a z ≤ r
def Period (a : Row) (r : Nat) :=
  ∀ z : Int, a (z + (2*(r:Int)+1)) = a z
def UnitStep (a : Row) :=
  ∀ (z d : Int), -1 ≤ d → d ≤ 1 → a z ≤ a (z+d) + 1

/-- c left stones and r-c right stones form an extension. At the right,
    the distance r+1-i is available if and only if the left count is <i. -/
def GoodCut (a : Row) (r : Nat) (y d : Int) (c : Nat) : Prop :=
  c ≤ r ∧ ∀ i : Nat, 1 ≤ i → i ≤ r →
    (i ≤ c → i ≤ a (y - d*i)) ∧
    (c < i → a (y - d*i + d*(2*(r:Int)+1)) < i)

def AllCuts (a : Row) (r : Nat) : Prop :=
  ∀ y d : Int, -1 ≤ d → d ≤ 1 → ∃ c, GoodCut a r y d c

theorem transport {a : Row} {r : Nat} (b : Bound a r) (g : AllCuts a r)
    (z d : Int) (u : -1 ≤ d) (v : d ≤ 1) :
    a (z + d*(2*(r:Int)+1)) ≤ a z := by
  let i := a z + 1
  by_cases hh : i ≤ r
  · obtain ⟨c,_,p⟩ := g (z+d*i) d u v
    have w := p i (by unfold i; omega) hh
    simp only [Int.add_sub_cancel] at w
    unfold i at w
    omega
  · have q := b (z+d*(2*(r:Int)+1))
    unfold i at hh
    omega

theorem periodic {a : Row} {r : Nat} (b : Bound a r) (g : AllCuts a r) :
    Period a r := by
  intro z
  have p := transport b g z 1 (by decide) (by decide)
  have q := transport b g (z+(2*(r:Int)+1)) (-1) (by decide) (by decide)
  simp only [Int.one_mul, Int.neg_mul, Int.add_neg_cancel_right] at p q
  exact Nat.le_antisymm p q

theorem shift {a : Row} {r : Nat} (p : Period a r)
    (z d : Int) (u : -1 ≤ d) (v : d ≤ 1) :
    a (z + d*(2*(r:Int)+1)) = a z := by
  have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl | rfl
  · have a' := p (z-(2*(r:Int)+1))
    rw [Int.sub_add_cancel] at a'
    simpa [Int.sub_eq_add_neg] using a'.symm
  · simp
  · simpa using p z

theorem loc {a : Row} {r c : Nat} {y d : Int} (p : Period a r)
    (u : -1 ≤ d) (v : d ≤ 1) (w : GoodCut a r y d c)
    (i : Nat) (l : 1 ≤ i) (h : i ≤ r) :
    i ≤ c ↔ i ≤ a (y - d*i) := by
  obtain ⟨x,t⟩ := w.2 i l h
  rw [shift p _ d u v] at t
  omega

theorem gentle {a : Row} {r : Nat} (b : Bound a r) (g : AllCuts a r) :
    UnitStep a := by
  intro z d u v
  by_cases t : 2 ≤ a z
  · obtain ⟨c,w⟩ := g (z+d*(a z)) d u v
    have m := loc (periodic b g) u v w (a z) (by omega) (b z)
    rw [Int.add_sub_cancel] at m
    have mx := m.mpr (Nat.le_refl _)
    have n := loc (periodic b g) u v w (a z-1) (by omega) (by have := b z; omega)
    have he : z+d*(a z)-(d*((a z-1:Nat):Int)) = z+d := by
      rw [Int.ofNat_sub (by omega),Int.mul_sub]
      simp only [Int.ofNat_one,Int.mul_one]
      omega
    rw [he] at n
    omega
  · omega

theorem initial (f : Nat → Prop)
    (step : ∀ i, 1 ≤ i → f (i+1) → f i) (r : Nat) :
    ∃ c ≤ r, ∀ i : Nat, 1 ≤ i → i ≤ r → (i ≤ c ↔ f i) := by
  induction r with
  | zero => exact ⟨0,Nat.le_refl _,fun i a b => by omega⟩
  | succ r ih =>
    obtain ⟨c,k,h⟩ := ih
    by_cases t : f (r+1)
    · have eq : c=r := by
        by_cases a : 1 ≤ r
        · have := (h r a (Nat.le_refl _)).mpr (step _ a t)
          omega
        · omega
      subst c
      refine ⟨r+1,Nat.le_refl _,?_⟩
      intro i l u
      by_cases p : i = r+1
      · subst i; exact iff_of_true (Nat.le_refl _) t
      · have ir : i ≤ r := by omega
        exact iff_of_true u ((h i l ir).mp ir)
    · refine ⟨c,by omega,?_⟩
      intro i l u
      by_cases p : i = r+1
      · subst i; exact iff_of_false (by omega) t
      · exact h i l (by omega)

theorem enough {a : Row} {r : Nat} (p : Period a r) (g : UnitStep a) : AllCuts a r := by
  intro y d u v
  let f (i : Nat) := i ≤ a (y-d*i)
  have step : ∀ i, 1 ≤ i → f (i+1) → f i := by
    intro i _ w
    have s := g (y - d*((i+1:Nat):Int)) d u v
    have e : y - d*((i+1:Nat):Int)+d = y-d*i := by
      rw [show ((i+1:Nat):Int) = (i:Int)+1 by omega, Int.mul_add, Int.mul_one]; omega
    rw [e] at s
    unfold f at *
    omega
  obtain ⟨c,h,q⟩ := initial f step r
  refine ⟨c,h,?_⟩
  intro i l z
  have hq := q i l z
  unfold f at hq
  rw [shift p _ d u v]
  omega

theorem iffShape {a : Row} {r : Nat} (b : Bound a r) :
    AllCuts a r ↔ Period a r ∧ UnitStep a :=
  ⟨fun g => ⟨periodic b g,gentle b g⟩,fun h => enough h.1 h.2⟩

theorem unique {a : Row} {r : Nat} (b : Bound a r) (g : AllCuts a r)
    (y d : Int) (u : -1 ≤ d) (v : d ≤ 1) :
    ∀ c w, GoodCut a r y d c → GoodCut a r y d w → c = w := by
  intro c w hc hw
  have h : ∀ i, 1 ≤ i → i ≤ r → (i ≤ c ↔ i ≤ w) :=
    fun i l q => (loc (periodic b g) u v hc i l q).trans
      (loc (periodic b g) u v hw i l q).symm
  have e := hc.1
  have t := hw.1
  have p := h c
  have q := h w
  omega

#print axioms iffShape
#print axioms unique
end Balanced

