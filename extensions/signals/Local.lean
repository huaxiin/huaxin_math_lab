import Init

/- Locality for a positional game on an arbitrary type of sites.
   E labels the original carriers. Several labels may have the same
   residual target. K is any allowed subfamily. V and E need not be finite.
   Writing w=x for White's reply represents a pass. -/
namespace Radius
variable {V E : Type}

structure State (V E : Type) where
  live : E → Prop
  need : E → V → Prop

def step (s : State V E) (x w : V) : State V E where
  live e := s.live e ∧ (s.need e w → w=x)
  need e i := s.need e i ∧ i≠x

def Done (s : State V E) (K : E → Prop) :=
  ∃ e, K e ∧ s.live e ∧ ∀ i, ¬ s.need e i

def Win : Nat → State V E → (E → Prop) → Prop
 | 0, s, K => Done s K
 | t+1, s, K => Done s K ∨ ∃ x, ∀ w, Win t (step s x w) K

def Part (A B : E → Prop) : Prop := ∀ e, A e → B e

theorem up {s : State V E} {A B : E → Prop} {t : Nat} (p : Part A B)
    (a : Win t s A) : Win t s B := by
  have done : ∀ q : State V E, Done q A → Done q B := by
    rintro q ⟨e,h,u,v⟩
    exact ⟨e,p e h,u,v⟩
  induction t generalizing s with
  | zero => exact done s a
  | succ t ih =>
    rw [Win] at a ⊢
    rcases a with a|⟨x,u⟩
    · exact Or.inl (done s a)
    · exact Or.inr ⟨x,fun w => ih (u w)⟩

theorem later {s : State V E} {K : E → Prop} {t : Nat} (p : Win t s K) :
    Win (t+1) s K := by
  induction t generalizing s with
  | zero => exact Or.inl p
  | succ t ih =>
    rw [Win] at p ⊢
    rcases p with a|⟨x,u⟩
    · exact Or.inl a
    · exact Or.inr ⟨x,fun w => ih (u w)⟩

/-- The family A has at least the same opportunities in b as in a. -/
def Include (A : E → Prop) (a b : State V E) :=
  ∀ e, A e → a.live e → b.live e ∧ ∀ i, a.need e i ↔ b.need e i

theorem Include.stepBoth {a b : State V E} {A : E → Prop}
    (f : Include A a b) (x w : V) : Include A (step a x w) (step b x w) := by
  rintro e h ⟨u,v⟩
  obtain ⟨l,t⟩ := f e h u
  exact ⟨⟨l,fun g => v ((t _).mpr g)⟩,fun i => and_congr (t i) Iff.rfl⟩

theorem Include.finished {a b : State V E} {A : E → Prop} (f : Include A a b)
    (g : Done a A) : Done b A := by
  obtain ⟨e,h,m,k⟩ := g
  obtain ⟨u,v⟩ := f e h m
  exact ⟨e,h,u,fun i r => k i ((v i).mpr r)⟩

theorem Include.transfer {a b : State V E} {A : E → Prop} {t : Nat} (f : Include A a b)
    (g : Win t a A) : Win t b A := by
  induction t generalizing a b with
  | zero => exact f.finished g
  | succ t ih =>
    rw [Win] at g ⊢
    rcases g with g|⟨x,u⟩
    · exact Or.inl (f.finished g)
    · exact Or.inr ⟨x,fun w => ih (f.stepBoth x w) (u w)⟩

/-- A subfamily that becomes winning in t only after x has a label
    that actually needed x before the round. -/
theorem touches {s : State V E} {A K : E → Prop} {x w : V} {t : Nat}
    (p : Part A K) (a : Win t (step s x w) A) (b : ¬Win t s K) :
    ∃ e, A e ∧ s.need e x := by
  apply Classical.byContradiction
  intro h
  have f : Include A (step s x w) s := by
    intro e g l
    exact ⟨l.1, fun i => ⟨fun q => q.1, fun q => ⟨q,fun eq => h ⟨e,g,eq ▸ q⟩⟩⟩⟩
  exact b (up p (f.transfer a))

/-- One-move wins need just one carrier. -/
theorem one {s : State V E} {K : E → Prop} (p : Win 1 s K) :
    ∃ e, K e ∧ Win 1 s (fun f => f=e) := by
  rw [Win] at p
  rcases p with ⟨e,k,l,n⟩|⟨x,h⟩
  · exact ⟨e,k,Or.inl ⟨e,rfl,l,n⟩⟩
  · have a : Done (step s x x) K := h x
    obtain ⟨e,k,l,n⟩ := a
    refine ⟨e,k,Or.inr ⟨x,?_⟩⟩
    intro w
    have g : s.need e w → w=x := fun v =>
      Classical.byContradiction (fun d => n w ⟨v,d⟩)
    exact ⟨e,rfl,⟨l.1,g⟩,n⟩

structure Space (V E : Type) where
  carrier : E → V → Prop
  dist : V → V → Nat
  unit : Nat
  localDiam : ∀ e i j, carrier e i → carrier e j → dist i j ≤ unit
  via : ∀ x i j, dist i j ≤ dist x i + dist x j

def Fits (g : Space V E) (s : State V E) :=
  ∀ e i, s.need e i → g.carrier e i

def Small (g : Space V E) (A : E → Prop) (r : Nat) :=
  ∀ e f, A e → A f → ∀ i j, g.carrier e i → g.carrier f j → g.dist i j ≤ r

def Box (g : Space V E) (K : E → Prop) (x : V) (r : Nat) : E → Prop :=
  fun e => K e ∧ ∀ i, g.carrier e i → g.dist x i ≤ r

def radius (g : Space V E) (t : Nat) := g.unit * 2^t

theorem twice (g : Space V E) (t : Nat) :
    radius g (t+1) = radius g t + radius g t := by
  unfold radius
  rw [Nat.pow_succ,← Nat.mul_assoc]
  omega

theorem anchored {g : Space V E} {s : State V E} {K A : E → Prop}
    {x w : V} {t r : Nat} (a : Fits g s) (b : ¬Win t s K)
    (p : Part A K) (v : Win t (step s x w) A) (d : Small g A r) :
    Part A (Box g K x r) := by
  obtain ⟨f,l,u⟩ := touches p v b
  exact fun e h => ⟨p e h,fun i k => d f e l h x i (a _ _ u) k⟩

theorem localized {g : Space V E} {s : State V E} {K : E → Prop} {t : Nat}
    (a : Fits g s) (p : Win (t+1) s K) :
    ∃ A, Part A K ∧ Win (t+1) s A ∧ Small g A (radius g t) := by
  induction t generalizing s with
  | zero =>
    obtain ⟨e,h,u⟩ := one p
    refine ⟨fun f => f=e,?_,u,?_⟩
    · intro f q; rw [q]; exact h
    · rintro i j ⟨⟩ ⟨⟩ x y l r
      simpa [radius] using g.localDiam _ x y l r
  | succ t ih =>
    by_cases shorter : Win (t+1) s K
    · obtain ⟨A,b,c,d⟩ := ih a shorter
      refine ⟨A,b,later c,?_⟩
      intro e f m n i j u v
      rw [twice]
      have h := d e f m n i j u v
      omega
    rw [Win] at p
    rcases p with z|⟨x,u⟩
    · exact False.elim (shorter (Or.inl z))
    refine ⟨Box g K x (radius g t),fun _ h => h.1,Or.inr ⟨x,?_⟩,?_⟩
    · intro w
      obtain ⟨A,b,c,d⟩ := ih (s:=step s x w) (fun e i z => a e i z.1) (u w)
      exact up (anchored a shorter b c d) c
    · intro e f m n i j z h
      have v := g.via x i j
      have y := m.2 i z
      have w := n.2 j h
      rw [twice]
      omega

/-- After x and w, survival for t+1 more Black moves can be tested
    using only carriers wholly in the box. The pre-round promise matters. -/
theorem exactBox {g : Space V E} {s : State V E} {K : E → Prop} {x w : V} {t : Nat}
    (a : Fits g s) (b : ¬Win (t+1) s K) :
    Win (t+1) (step s x w) K ↔
    Win (t+1) (step s x w) (Box g K x (radius g t)) := by
  constructor
  · intro p
    obtain ⟨A,d,r,v⟩ := localized (g:=g) (s:=step s x w) (fun e i z => a e i z.1) p
    exact up (anchored a b d r v) r
  · exact up (fun _ h => h.1)

#print axioms localized
#print axioms exactBox
end Radius

