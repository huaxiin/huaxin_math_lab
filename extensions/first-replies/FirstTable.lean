import Corridor
open Relay Relay.Mark
namespace Threats.Program
open Correlation Intervals
variable {p : Square → Square} {L : List Square → Prop}

/-- The closed straight segment, tested on grid points. Any internal
    point has a common rational parameter in all four projections. -/
def segment (p : Square → Square) (x z : Square) :=
  z=x ∨ z=p x ∨ (x≠p x ∧ ∃ a b : Int, 0<a ∧ a<b ∧
    ∀ d, b*(coord d z - coord d x)=a*(coord d (p x) - coord d x))

theorem segmentLegal (p : Square → Square) : admissible p (segment p) := by
  refine ⟨fun _ => ⟨.inl rfl,.inr (.inl rfl)⟩,?_⟩
  rintro x z (r|r|⟨ne,a,b,q,t,v⟩)
  · exact .inl r
  · exact .inr (.inl r)
  refine .inr (.inr ⟨ne,?_⟩)
  intro d h
  let u := coord d z - coord d x
  let w := coord d (p x) - coord d x
  have f : b*u=a*w := v d
  have e : 0 ≤ b := by omega
  by_cases i : 0<w
  · have y : b*0<b*u := by rw [Int.mul_zero,f]; exact Int.mul_pos q i
    have r : b*u<b*w := by rw [f]; exact Int.mul_lt_mul_of_pos_right t i
    have l := Int.lt_of_mul_lt_mul_left y e
    have m := Int.lt_of_mul_lt_mul_left r e
    unfold u w at *
    exact .inl (by omega)
  have j : w<0 := by unfold w at *; omega
  have y : b*u<b*0 := by rw [Int.mul_zero,f]; exact Int.mul_neg_of_pos_of_neg q j
  have r : b*w<b*u := by rw [f]; exact Int.mul_lt_mul_of_neg_right t j
  have l := Int.lt_of_mul_lt_mul_left y e
  have m := Int.lt_of_mul_lt_mul_left r e
  unfold u w at *
  exact .inr (by omega)

def respects (p : Square → Square) (q : Board Square) :=
  ∀ x, p x≠x → q x=black → q (p x)=white

theorem enforce (inv : ∀ x, p (p x)=x) {q : Board Square}
    (c : respects p q) (x : Square) (v : q x=free) :
    Turn q x (write p q x) ∧ respects p (write p q x) := by
  classical
  constructor
  · have named (i : Square) (m : New q (write p q x) i) : i=p x := by
      apply Classical.byContradiction
      intro d
      have h := m.2
      by_cases j : i=x <;> simp [write,d,j,m.1] at h
    refine ⟨v,by simp [write],?_,fun i j a b => (named _ a).trans (named _ b).symm⟩
    intro i n
    by_cases w : i=p x
    · subst i
      cases h : q (p x) with
      | black =>
        have z := c _ (by rw [inv]; exact Ne.symm n) h
        rw [inv,v] at z
        contradiction
      | free => exact .inr ⟨h,by simp [write,n]⟩
      | white => exact .inl (by simp [write,n])
    exact .inl (by simp [write,n,w])
  intro y e h
  by_cases j : y=x
  · subst y
    simp [write,e]
  by_cases m : y=p x
  · simp only [write,ite_eq_right j,ite_eq_left m] at h
    contradiction
  have yb : q y=black := by simpa [write,j,m] using h
  have l : p y≠x := by
    intro r
    exact m ((inv y).symm.trans (congrArg p r))
  have t := c _ e yb
  simp only [write,ite_eq_right l]
  split
  · rfl
  exact t

theorem byPairs (f : fixed L) : ∃ p, clear p ∧ Closed (loss L) (respects p) ∧
    ∀ Z, conforms (respects p) (fun _ => True) p Z := by
  obtain ⟨P,v,m⟩ := f
  have choice (x : Square) : ∃ y, (x=y ∨ P x y) ∧ ∀ z, P x z → y=z := by
    by_cases t : ∃ z, P x z
    · obtain ⟨y,u⟩ := t
      exact ⟨y,.inr u,fun _ a => (v.uniq u a).1⟩
    exact ⟨x,.inl rfl,fun z a => False.elim (t ⟨z,a⟩)⟩
  obtain ⟨p,h⟩ := Classical.skolem.mp choice
  have inv (x) : p (p x)=x := by
    rcases (h x).1 with r|r
    · rw [← r,← r]
    exact (h _).2 _ (v.sym r)
  have unique : clear p := fun x y eq => (inv x).symm.trans ((congrArg p eq).trans (inv y))
  refine ⟨p,unique,⟨?_,?_,?_⟩,fun _ q g x _ z _ _ => (enforce inv g x z).2⟩
  · intro x _ j
    contradiction
  · rintro q g ⟨s,a,b⟩
    obtain ⟨x,y,r,i,j⟩ := m s a
    have u := (h x).2 y r
    have w := g x (fun l => (v.uniq r r).2 (l.symm.trans u)) (b x i)
    rw [u,b y j] at w
    contradiction
  intro q g x z
  have t := enforce inv g x z
  exact ⟨_,t.2,t.1⟩

theorem segmentIff (e : enumerable L) (z : locallyOrdered axes L) :
    (∃ I p, Closed (loss L) I ∧ clear p ∧ conforms I (fun _ => True) p (segment p))
      ↔ fixed L := by
  constructor
  · rintro ⟨I,p,c,u,a⟩
    exact fromCorridors (segmentLegal _) u e z c a
  intro f
  obtain ⟨p,u,c,v⟩ := byPairs f
  exact ⟨_,p,c,u,v _⟩

#print axioms segmentLegal
#print axioms byPairs
#print axioms segmentIff
end Threats.Program

