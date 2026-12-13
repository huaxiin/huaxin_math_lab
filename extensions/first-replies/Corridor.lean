import Program
import ArrowEnds
import Crossing
open Relay Relay.Mark
namespace Threats.Program
open Correlation Intervals
variable {p : Square → Square} {M : Square → Prop}

/-- Any open Euclidean segment on the board is strictly between its
    endpoints in every nonconstant line coordinate. We also allow
    any other guard cells enjoying exactly this property. -/
def middle (x y z : Square) :=
  x≠y ∧ ∀ d, coord d x ≠ coord d y →
    (coord d x < coord d z ∧ coord d z < coord d y) ∨
    (coord d y < coord d z ∧ coord d z < coord d x)

def admissible (p : Square → Square) (Z : Square → Square → Prop) :=
  (∀ y, Z y y ∧ Z y (p y)) ∧
  ∀ x z, Z x z → z=x ∨ z=p x ∨ middle x (p x) z

def clear (p : Square → Square) := ∀ x y, p x=p y → x=y

theorem decreasing (f : Square → Int) (s : List Square) :
    ∃ t : List Square, t.Perm s ∧ t.Pairwise fun x y => f y ≤ f x := by
  induction lent : s.length using Nat.strongRecOn generalizing s with
  | ind k ih =>
    by_cases z : s=[]
    · subst s; exact ⟨[],List.Perm.refl _,List.Pairwise.nil⟩
    obtain ⟨x,m,v⟩ := Arrow.smallest (fun i => -f i) s z
    have l : (s.erase x).length < k := by
      have pos := List.length_pos_of_mem m
      rw [List.length_erase_of_mem m]
      omega
    obtain ⟨t,h,g⟩ := ih _ l (s.erase x) rfl
    refine ⟨x::t,(h.cons x).trans (List.perm_cons_erase m).symm,
      List.pairwise_cons.mpr ⟨?_,g⟩⟩
    intro y u
    have a := v y (List.mem_of_mem_erase (h.subset u))
    exact Int.le_of_neg_le_neg a

theorem withDistinct {X : Type} {f : X → X → Prop} {l : List X}
    (n : l.Nodup) (h : l.Pairwise f) {P : X → X → Prop}
    (k : ∀ x ∈ l, ∀ y ∈ l, x≠y → f x y → P x y) : l.Pairwise P := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    obtain ⟨c,d⟩ := List.pairwise_cons.mp h
    have add (y) (t : y ∈ l) := List.mem_cons_of_mem x t
    apply List.pairwise_cons.mpr
    exact ⟨fun y u => k x List.mem_cons_self y (add y u)
      (fun e => a (e.symm ▸ u)) (c y u),
      ih b d (fun y v z g => k y (add y v) z (add z g))⟩

theorem sortPartial {Z : Square → Square → Prop} (v : admissible p Z)
    (u : ∀ x, M x → ∀ y, M y → p x=p y → x=y) {A : Square → Prop} (w : axes A) : orderable M p Z A := by
  obtain ⟨d,c,rfl⟩ := w
  intro s n a b
  let f (i) : Int := (coord d (p i) - c).natAbs
  obtain ⟨t,r,e⟩ := decreasing f s
  refine ⟨t,r,withDistinct (r.symm.nodup n) e ?_⟩
  intro x m y l ne h
  have ax : coord d x=c := a x (r.subset m)
  have ay : coord d y=c := a y (r.subset l)
  have bx : p x=x ∨ coord d (p x)≠c := (b x (r.subset m)).2
  have by' : p y=y ∨ coord d (p y)≠c := (b y (r.subset l)).2
  have ny : p x≠y := by
    intro j
    rcases bx with k|k
    · exact ne (k.symm.trans j)
    exact k (j.symm ▸ ay)
  have nx : x≠p y := by
    intro j
    rcases by' with k|k
    · exact ne (j.trans k)
    exact k (j ▸ ax)
  constructor
  · intro j
    obtain z := ((v.2 y x j).resolve_left ne).resolve_left nx
    have b' := by'.resolve_left (Ne.symm z.1)
    have between := z.2 d (by omega)
    omega
  intro j
  obtain z := ((v.2 y (p x) j).resolve_left ny).resolve_left (fun i => ne (u x (b x (r.subset m)).1 y (b y (r.subset l)).1 i))
  have b' := by'.resolve_left (Ne.symm z.1)
  have between := z.2 d (by omega)
  unfold f at h
  omega

theorem sortBoard {Z : Square → Square → Prop} (v : admissible p Z)
    (u : clear p) {A : Square → Prop} (w : axes A) : orderable M p Z A :=
  sortPartial v (fun x _ y _ e => u x y e) w

theorem fromCorridors {Z : Square → Square → Prop} (v : admissible p Z)
    (u : clear p) {L : List Square → Prop} {I : Board Square → Prop}
    (e : enumerable L) (z : locallyOrdered axes L)
    (c : Closed (loss L) I) (a : conforms I (fun _ => True) p Z) :
    fixed L :=
  collapse c linearAxes e z a v.1 (fun _ k => sortBoard v u k)

#print axioms sortBoard
#print axioms fromCorridors
end Threats.Program

