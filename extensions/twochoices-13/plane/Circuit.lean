import Init
/- A fixed set of up to two replies at each point, in either order.
   A loop encodes a missing reply, and a pass is always allowed.
   A minimal nonempty set closed under some available internal reply
   plays the role of a directed cycle. -/
noncomputable section
open Classical
namespace Flex
universe u
variable {X : Type u}

structure Board (X : Type u) where
  L : Nat → X → Prop
  linear : ∀ {k j x y}, L k x → L k y → L j x → L j y → x ≠ y → k = j
  f : X → X
  g : X → X
  V : List X
  E : List Nat
  nv : V.Nodup
  ne : E.Nodup
  inside : ∀ {k x}, L k x → x∈V
  spans : ∀ {k x}, L k x → k∈E

namespace Board
variable (T : Board X) {x y z : X} {k j : Nat}

def arrow (x y : X) := x ≠ y ∧ (y=T.f x ∨ y=T.g x)
def step (k : Nat) (x y : X) := T.L k x ∧ T.L k y ∧ T.arrow x y
def fork (k : Nat) (x : X) := ∃ y, T.step k x y

structure Stable (k : Nat) (S : X → Prop) : Prop where
  some : ∃ x, S x
  on : ∀ x, S x → T.L k x
  next : ∀ x, S x → ∃ y, S y ∧ T.arrow x y

structure Ring (k : Nat) (S : X → Prop) : Prop extends T.Stable k S where
  least : ∀ U, T.Stable k U → (∀ x, U x → S x) → ∀ x, S x → U x

def active (k : Nat) (x : X) := ∃ S, T.Ring k S ∧ S x
def core (k : Nat) (x : X) := ∀ S, T.Ring k S → S x
def alone (k : Nat) (x : X) := T.active k x ∧ ¬ ∃ j, j≠k ∧ T.active j x
def splitAt (k : Nat) (x : X) := T.active k x ∧ ∃ j, j≠k ∧ T.active j x
def major (k : Nat) (x : X) := T.splitAt k x ∧ T.core k x
def loan (k : Nat) (x : X) := T.active k x ∧ ∃ j, j≠k ∧ T.major j x
def loose (k : Nat) (x : X) := T.splitAt k x ∧ ∀ j, ¬ T.major j x

theorem minRing {S : X → Prop} (a : T.Stable k S) :
    ∃ U, T.Ring k U ∧ (∀ x, U x → S x) := by
  by_cases v : ∀ U, T.Stable k U → (∀ x, U x → S x) → ∀ x, S x → U x
  · exact ⟨S,⟨a,v⟩,fun _ e => e⟩
  obtain ⟨U,p⟩ := Classical.not_forall.mp v
  obtain ⟨b,n⟩ := Classical.not_imp.mp p
  obtain ⟨c,d⟩ := Classical.not_imp.mp n
  obtain ⟨x,h⟩ := Classical.not_forall.mp d
  obtain ⟨u,w⟩ := Classical.not_imp.mp h
  obtain ⟨R,g,f⟩ := minRing b
  exact ⟨R,g,fun y e => c y (f _ e)⟩
termination_by (T.V.filter fun x => decide (S x)).length
decreasing_by
  have e : x ∈ T.V.filter (fun i => decide (S i)) := by
    simp [T.inside (a.on x u),u]
  have q : x ∉ T.V.filter (fun i => decide (U i)) := by simp [w]
  have sub : x :: T.V.filter (fun i => decide (U i)) ⊆ T.V.filter (fun i => decide (S i)) := by
    intro y j
    rcases List.mem_cons.mp j with rfl|v
    · exact e
    simp only [List.mem_filter,decide_eq_true_eq] at v ⊢
    exact ⟨v.1,c _ v.2⟩
  have r := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨q,T.nv.filter _⟩) sub
  rw [List.length_cons] at r
  exact r

theorem site (p : T.active k x) : T.L k x := by
  obtain ⟨S,g,e⟩ := p;exact g.on _ e

theorem uses (p : T.active k x) : T.fork k x := by
  obtain ⟨S,g,e⟩ := p
  obtain ⟨y,u,m⟩ := g.next _ e
  exact ⟨y,g.on _ e,g.on _ u,m⟩

theorem labels {i : Nat} (a : T.active k x) (b : T.active j x)
    (c : T.active i x) (d : k≠j) : i=k ∨ i=j := by
  obtain ⟨y,p,q,h,e⟩ := T.uses a
  obtain ⟨z,r,s,l,f⟩ := T.uses b
  obtain ⟨w,t,u,v,g⟩ := T.uses c
  have yz : y≠z := fun e => d (T.linear p q r (e.symm ▸ s) h)
  have either : w=y ∨ w=z := by
    rcases g with g|g <;> rcases e with e|e <;> rcases f with f|f <;> simp_all
  rcases either with e|e
  · exact .inl (T.linear t u p (e.symm ▸ q) v)
  exact .inr (T.linear t u r (e.symm ▸ s) v)

theorem options (a : T.step k x y) (b : T.step j x z) (d : k≠j)
    {w : X} (c : T.arrow x w) : w=y ∨ w=z := by
  have yz : y≠z := fun e => d (T.linear a.1 a.2.1 b.1 (e.symm ▸ b.2.1) a.2.2.1)
  rcases c.2 with g|g <;> rcases a.2.2.2 with e|e <;> rcases b.2.2.2 with f|f <;>
    simp_all

theorem uniqueIn (a : T.splitAt k x) (b : T.step k x y) (c : T.step k x z) : y=z := by
  obtain ⟨_,j,d,h⟩ := a
  obtain ⟨w,m⟩ := T.uses h
  exact (T.options b m d.symm c.2.2).resolve_right
    (fun e => d (T.linear m.1 m.2.1 c.1 (e ▸ c.2.1) m.2.2.1)) |>.symm

theorem contrast (a : T.splitAt k x) (p : T.core k x) (b : T.step k x y) :
    T.core k y := by
  intro S r
  have u := p S r
  obtain ⟨z,v,g⟩ := r.next _ u
  exact (T.uniqueIn a ⟨r.on _ u,r.on _ v,g⟩ b) ▸ v

theorem separate {A B : X → Prop} (a : T.Ring k A) (b : T.Ring k B)
    (s : ∀ x, T.active k x → T.splitAt k x) (e : A x) (m : ¬ B x) :
    ∀ y, A y → ¬ B y := by
  intro y u v
  let C := fun z => A z ∧ B z
  have c : T.Stable k C := by
    refine ⟨⟨y,u,v⟩,fun z h => a.on _ h.1,?_⟩
    intro z h
    obtain ⟨i,l,r⟩ := a.next _ h.1
    obtain ⟨j,d,f⟩ := b.next _ h.2
    have eq := T.uniqueIn (s z ⟨A,a,h.1⟩) ⟨a.on _ h.1,a.on _ l,r⟩ ⟨b.on _ h.2,b.on _ d,f⟩
    exact ⟨i,⟨l,eq.symm ▸ d⟩,r⟩
  exact m (a.least C c (fun _ r => r.1) x e).2

theorem two {S : X → Prop} (h : T.Ring k S) :
    ∃ x y, x≠y ∧ S x ∧ S y := by
  obtain ⟨x,m⟩ := h.some
  obtain ⟨y,n,r⟩ := h.next _ m
  exact ⟨x,y,r.1,m,n⟩

#print axioms minRing
#print axioms separate
end Board
end Flex
