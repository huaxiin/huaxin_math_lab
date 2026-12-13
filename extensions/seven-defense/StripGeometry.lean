import Init

/- Absolute integer coordinates.  B is extended by False off the strip.
   Every statement here concerns coverage.  No assumption about a policy
   is hidden in the definitions of the lines. -/
namespace StripGeometry

abbrev Board := Int → Int → Prop

def inside (n i : Int) : Prop := 0 ≤ i ∧ i < n

def slope (d : Int) : Prop := d = (-1) ∨ d = 0 ∨ d = 1

instance (d : Int) : Decidable (slope d) := by unfold slope; infer_instance
instance (n i : Int) : Decidable (inside n i) := by unfold inside; infer_instance

structure FourSafe (B : Board) : Prop where
  short : ∀ y d : Int, slope d → (∀ i, inside 4 i → B i (y + d*i)) → False
  long : ∀ x y : Int, inside 4 x → (∀ i, inside 7 i → B x (y+i)) → False

structure CapSafe (B : Board) : Prop extends FourSafe B where
  vertical : ∀ x : Int, inside 4 x → (∀ i, inside 4 i → B x i) → False
  left : B 2 0 → B 1 1 → B 0 2 → False
  right : B 1 0 → B 2 1 → B 3 2 → False
  pair : B 1 0 → B 0 1 → False

def lower (B : Board) (a : Int) : Board := fun x j => 0 ≤ j ∧ B x (a-1-j)
def upper (B : Board) (a : Int) : Board := fun x j => 0 ≤ j ∧ B x (a+j)

theorem join (B : Board) (a : Int)
    (lo : CapSafe (lower B a)) (hi : CapSafe (upper B a)) : FourSafe B := by
  constructor
  · intro y d hd run
    have low : ∀ x j, 0 ≤ j → inside 4 x → a-1-j = y+d*x → lower B a x j := by
      intro x j hj hx he
      exact ⟨hj, he.symm ▸ run x hx⟩
    have high : ∀ x j, 0 ≤ j → inside 4 x → a+j = y+d*x → upper B a x j := by
      intro x j hj hx he
      exact ⟨hj, he.symm ▸ run x hx⟩
    rcases hd with hd | hd | hd <;> subst d
    · by_cases c : y < a
      · apply lo.short (a-1-y) 1 (by decide)
        intro x hx
        apply low <;> unfold inside at * <;> omega
      by_cases e : a+3 ≤ y
      · apply hi.short (y-a) (-1) (by decide)
        intro x hx
        apply high <;> unfold inside at * <;> omega
      have h : y=a ∨ y=a+1 ∨ y=a+2 := by omega
      rcases h with h | h | h
      · apply lo.right <;> apply low <;> first | decide | omega
      · apply hi.pair <;> apply high <;> first | decide | omega
      · apply hi.left <;> apply high <;> first | decide | omega
    · by_cases c : y < a
      · apply lo.short (a-1-y) 0 (by decide)
        intro x hx
        apply low <;> unfold inside at * <;> omega
      · apply hi.short (y-a) 0 (by decide)
        intro x hx
        apply high <;> unfold inside at * <;> omega
    · by_cases c : y+3 < a
      · apply lo.short (a-1-y) (-1) (by decide)
        intro x hx
        apply low <;> unfold inside at * <;> omega
      by_cases e : a ≤ y
      · apply hi.short (y-a) 1 (by decide)
        intro x hx
        apply high <;> unfold inside at * <;> omega
      have h : y=a-3 ∨ y=a-2 ∨ y=a-1 := by omega
      rcases h with h | h | h
      · apply lo.left <;> apply low <;> first | decide | omega
      · apply lo.pair <;> apply low <;> first | decide | omega
      · apply hi.right <;> apply high <;> first | decide | omega
  · intro x y hx run
    have low : ∀ j, 0 ≤ j → y ≤ a-1-j → a-1-j ≤ y+6 → lower B a x j := by
      intro j hj u v
      refine ⟨hj, ?_⟩
      have t := run (a-1-j-y) (by unfold inside; omega)
      rwa [show y+(a-1-j-y) = a-1-j by omega] at t
    have high : ∀ j, 0 ≤ j → y ≤ a+j → a+j ≤ y+6 → upper B a x j := by
      intro j hj u v
      refine ⟨hj, ?_⟩
      have t := run (a+j-y) (by unfold inside; omega)
      rwa [show y+(a+j-y) = a+j by omega] at t
    by_cases l : y+6 < a
    · apply lo.long x (a-7-y) hx
      intro i iw
      apply low <;> unfold inside at iw <;> omega
    by_cases h : a ≤ y
    · apply hi.long x (y-a) hx
      intro i iw
      apply high <;> unfold inside at iw <;> omega
    by_cases t : y+3 < a
    · apply lo.vertical x hx
      intro i iw
      apply low <;> unfold inside at iw <;> omega
    · apply hi.vertical x hx
      intro i iw
      apply high <;> unfold inside at iw <;> omega

structure StripSafe (B : Board) : Prop where
  across : ∀ x y d : Int, slope d →
    (∀ i, inside 7 i → B (x+i) (y+d*i)) → False
  vertical : ∀ x y : Int, (∀ i, inside 7 i → B x (y+i)) → False

def tile (B : Board) (k : Int) : Board := fun x y => B (4*k+x) y

theorem seven (B : Board) (all : ∀ k : Int, FourSafe (tile B k)) : StripSafe B := by
  constructor
  · intro x y d hd line
    let s := (-x)%4
    let k := -((-x)/4)
    have eq : x+s = 4*k := by dsimp [s,k]; omega
    apply (all k).short (y+d*s) d hd
    intro i hi
    have t := line (s+i) (by unfold inside at *; dsimp [s]; omega)
    rw [Int.mul_add, ← Int.add_assoc, ← Int.add_assoc, eq] at t
    exact t
  · intro x y line
    apply (all (x/4)).long (x%4) y (by unfold inside; omega)
    intro i hi
    unfold tile
    rw [show 4*(x/4) + x%4 = x by omega]
    exact line i hi

theorem joined_strip (B : Board) (a : Int → Int)
    (down : ∀ k, CapSafe (lower (tile B k) (a k)))
    (up : ∀ k, CapSafe (upper (tile B k) (a k))) : StripSafe B :=
  seven B (fun k => join _ (a k) (down k) (up k))

#print axioms joined_strip
end StripGeometry

