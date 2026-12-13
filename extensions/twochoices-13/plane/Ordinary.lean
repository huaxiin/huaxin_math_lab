import BoxGrid
namespace Flex.Grid
open Board
def inside (w h : Nat) (p : Pt) := p.1 < w ∧ p.2 < h
def fits (w h : Nat) (d : Dir) (p : Pt) :=
  ∀ i, i≤6 → inside w h (squareAt d p i)
def real (w h : Nat) (z : Window) := ∃ d p, z=win d p ∧ fits w h d p

/-- A defence with at most two predeclared replies per square. A pass is
    encoded by y=x. Black may attack anywhere in the entire box. -/
structure Defence (w h : Nat) where
  f : Pt → Pt
  g : Pt → Pt
  inv : SetOf Pt → SetOf Pt → Prop
  empty : inv blank blank
  safe : ∀ B W, inv B W → ∀ d p, fits w h d p →
    (∀ i, i≤6 → ¬W (squareAt d p i)) → ∃ i, i≤6 ∧ ¬B (squareAt d p i)
  move : ∀ B W, inv B W → ∀ x, inside w h x → ¬B x → ¬W x →
    ∃ y, inside w h y ∧ (y=x ∨ (x≠y ∧ (y=f x ∨ y=g x))) ∧ ¬B y ∧
      inv (played B x) (added W x y)

variable {w h : Nat} {s : List Window}
def sample (D : Defence w h) (n : s.Nodup) (g : ∀ z∈s, real w h z) :
    (make w h s n).Protect where
  f := D.f
  g := D.g
  inv := D.inv
  empty := D.empty
  move := by
    intro B W v x h nb nw
    obtain ⟨y,u,m,p,t⟩ := D.move _ _ v x (onBox.mp h) nb nw
    exact ⟨y,onBox.mpr u,m,p,t⟩
  safe := by
    intro B W v k e c _
    obtain ⟨d,p,u,m⟩ := g _ (atMem e)
    have f (i) (a : i≤6) : (make w h s n).line k (squareAt d p i) := by
      refine ⟨onBox.mpr (m i a),?_⟩
      change (atIndex s k).covers 6 _
      rw [u,ordinary]
      exact ⟨i,a,rfl⟩
    obtain ⟨i,l,p0⟩ := D.safe _ _ v d p m (fun i a => c _ (f i a))
    exact ⟨_,f _ l,p0⟩

/-- Projection of a strategy to an arbitrary smaller lower-left rectangle. -/
def restrict (D : Defence w h) {u v : Nat} (a : u≤w) (b : v≤h) : Defence u v where
  f := D.f
  g := D.g
  inv B W := ∃ W', D.inv B W' ∧ ∀ x, inside u v x → (W' x ↔ W x)
  empty := ⟨blank,D.empty,fun _ _ => Iff.rfl⟩
  safe := by
    rintro B W ⟨W',t,e⟩ d p s empty
    apply D.safe B W' t d p
    · intro i n
      exact ⟨Nat.lt_of_lt_of_le (s i n).1 a,Nat.lt_of_lt_of_le (s i n).2 b⟩
    exact fun i n y => empty i n ((e _ (s i n)).mp y)
  move := by
    rintro B W ⟨W',t,e⟩ x s nb nw
    obtain ⟨y,_,q,f,r⟩ := D.move _ _ t x
      ⟨Nat.lt_of_lt_of_le s.1 a,Nat.lt_of_lt_of_le s.2 b⟩ nb (fun z => nw ((e _ s).mp z))
    by_cases h : inside u v y
    · refine ⟨y,h,q,f,_,r,?_⟩
      intro z g
      exact or_congr Iff.rfl (e z g)
    refine ⟨x,s,.inl rfl,nb,_,r,?_⟩
    intro z g
    have d : z≠y := fun a => h (a ▸ g)
    simp [added,d,e z g]

#print axioms restrict
end Flex.Grid
