import Init
/- The true seven-cell targets in absolute coordinates. -/
namespace StripGeometry
abbrev Board := Int → Int → Prop
def inside (n i : Int) : Prop := 0 ≤ i ∧ i < n
def slope (d : Int) : Prop := d = (-1) ∨ d = 0 ∨ d = 1
structure StripSafe (B : Board) : Prop where
  across : ∀ x y d : Int, slope d →
    (∀ i, inside 7 i → B (x+i) (y+d*i)) → False
  vertical : ∀ x y : Int, (∀ i, inside 7 i → B x (y+i)) → False

end StripGeometry
