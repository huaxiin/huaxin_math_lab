import Colours
namespace Threats.Colours

/-- The three axis intersections have coordinates 0, a, b in the
    horizontal direction, and 0, -a, b in the vertical direction.
    The two diagonals meet at a point of abscissa m. -/
def spans (a b r : Int) :=
  a≤r ∧ -a≤r ∧ b≤r ∧ -b≤r ∧ a-b≤r ∧ b-a≤r

theorem crossLength (a b m i j : Int) (av : a≠0) (bv : b≠0)
    (different : a≠b) (apart : -a≠b) (meet : 2*m=a+b)
    (H : spans a b i) (V : spans (-a) b j) :
    3≤i ∧ 3≤j ∧ 7≤i+j := by
  unfold spans at *
  omega

/-- k is the length sought and g the number of windows assigned to this
    part. Alternatives are upper bounds, not claims of realizability.
    'seen' counts cells in parts allowed to see colours. -/
inductive Estimate (k : Int) : Int → Int → Int → Prop where
  | matching (n s g r : Int) (cover : g≤(k-1)*r) (pos : 0≤s)
      (space : 2*r≤n) : Estimate k n s g
  | four (g s : Int) (pos : 0≤s) (sum : g≤4*k-11) : Estimate k 6 s g
  | five (g : Int) (sum : g≤3*k-5) : Estimate k 5 5 g
  | coloured (g : Int) (sum : g≤4*k-7) : Estimate k 6 6 g

theorem countWindow {k n s g : Int} (lo : 2≤k) (hi : k≤8)
    (h : Estimate k n s g) :
    6*g ≤ 3*(k-1)*n+max 0 (k-4)*s := by
  cases h with
  | matching n s g r cover pos space =>
    have e := Int.mul_le_mul_of_nonneg_left space (show 0≤k-1 by omega)
    have f : 0≤max 0 (k-4)*s := Int.mul_nonneg (by omega) pos
    rw [Int.mul_left_comm] at e
    rw [Int.mul_assoc]
    omega
  | four g s pos sum =>
    have f : 0≤max 0 (k-4)*s := Int.mul_nonneg (by omega) pos
    omega
  | five => omega
  | coloured => omega

def counts (k : Int) : List (Int × Int × Int) → Prop
  | [] => True
  | (n,s,g)::t => Estimate k n s g ∧ counts k t

def total (f : Int × Int × Int → Int) (L : List (Int × Int × Int)) :=
  (L.map f).sum

theorem allGroups (k : Int) (L : List (Int × Int × Int)) (lo : 2≤k) (hi : k≤8)
    (h : counts k L) :
    6 * total (fun r => r.2.2) L ≤
       3*(k-1)*total (fun r => r.1) L+max 0 (k-4)*total (fun r => r.2.1) L := by
  induction L with
  | nil => simp [total]
  | cons head L ih =>
    obtain ⟨n,s,g⟩ := head
    change Estimate k n s g ∧ counts k L at h
    have a := ih h.2
    have b := countWindow lo hi h.1
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at a ⊢
    omega

#print axioms crossLength
#print axioms countWindow
#print axioms allGroups
end Threats.Colours

