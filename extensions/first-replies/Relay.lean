import Init

/- A board is recorded just before a black move. A temporary pass convention for
   White is eliminated in noPass, using only monotonicity in the black stones. -/
namespace Relay
universe u
inductive Mark where
  | free | black | white
  deriving DecidableEq
open Mark

abbrev Board (X : Type u) := X → Mark
def New (p q : Board X) (y : X) : Prop := p y = free ∧ q y = white

structure Turn (p : Board X) (x : X) (q : Board X) : Prop where
  legal : p x = free
  attack : q x = black
  rest : ∀ y, y ≠ x → q y = p y ∨ New p q y
  unique : ∀ y z, New p q y → New p q z → y = z

def BlackMono (A : Board X → Prop) : Prop :=
  ∀ p q, (∀ i, p i = black → q i = black) → A p → A q

structure Closed (bad good : Board X → Prop) : Prop where
  empty : good (fun _ => free)
  safe : ∀ p, good p → ¬ bad p
  play : ∀ p, good p → ∀ x, p x = free → ∃ q, good q ∧ Turn p x q

def Defends (bad : Board X → Prop) : Prop := ∃ good, Closed bad good

def Extra (p r : Board X) : Prop := ∀ i, r i = p i ∨ New p r i

def Full (p : Board X) (x : X) (q : Board X) : Prop :=
  Turn p x q ∧ ((∃ j, p j = free ∧ j ≠ x) → ∃ j, New p q j)

theorem realReply {p q r : Board X} {x : X}
    (a : Extra p r) (b : Turn p x q) (e : r x = free) :
    ∃ s, Extra q s ∧ Full r x s := by
  classical
  have choose : ∃ W : X → Prop,
      (∀ y, W y → r y = free ∧ y ≠ x) ∧
      (∀ y z, W y → W z → y = z) ∧
      (∀ y, New p q y → r y = free → W y) ∧
      ((∃ y, r y = free ∧ y ≠ x) → ∃ y, W y) := by
    by_cases d : ∃ y, New p q y ∧ r y = free
    · obtain ⟨y,ny,ry⟩ := d
      have ne : y ≠ x := by
        intro t; subst y; cases b.attack.symm.trans ny.2
      exact ⟨fun i => i=y,fun i c => c.symm ▸ ⟨ry,ne⟩,fun _ _ l k => l.trans k.symm,
        fun i u _ => b.unique i y u ny,fun _ => ⟨y,rfl⟩⟩
    by_cases g : ∃ y, r y = free ∧ y ≠ x
    · obtain ⟨y,hy⟩ := g
      exact ⟨fun i => i=y,fun _ c => c.symm ▸ hy,fun _ _ l k => l.trans k.symm,
        fun i a b => False.elim (d ⟨i,a,b⟩),fun _ => ⟨y,rfl⟩⟩
    exact ⟨fun _ => False,fun _ h => False.elim h,fun _ _ h => False.elim h,
      fun i a b => d ⟨i,a,b⟩,fun h => False.elim (g h)⟩
  obtain ⟨W,valid,once,must,fill⟩ := choose
  let s := fun i => if i = x then black else if W i then white else r i
  have claim : ∀ y, W y → New r s y := by
    intro y hy
    exact ⟨(valid y hy).1,by simp [s,(valid y hy).2,hy]⟩
  have inv : ∀ y, New r s y → W y := by
    intro y t
    apply Classical.byContradiction; intro nw
    have z := t.2
    by_cases u : y=x <;> simp [s,u,nw,t.1] at z
  refine ⟨s,?_,⟨e,by simp [s],?_,?_⟩,?_⟩
  · intro y
    by_cases ne : y=x
    · subst y; exact .inl (by simp [s,b.attack])
    rcases b.rest y ne with fix | change
    · by_cases wy : W y
      · have hh : p y = free := by
          rcases a y with z | z
          · exact z.symm.trans (valid y wy).1
          · exact z.1
        exact .inr ⟨fix.trans hh,(claim y wy).2⟩
      · simpa [New,fix,s,ne,wy] using a y
    · have hw : s y = white := by
        rcases a y with z | z
        · exact (claim y (must y change (z.trans change.1))).2
        · simp [s,ne,z.2]
      exact .inl (hw.trans change.2.symm)
  · intro y ne
    by_cases u : W y
    · exact .inr (claim y u)
    · exact .inl (by simp [s,ne,u])
  · exact fun y z hy hz => once y z (inv y hy) (inv z hz)
  · intro d
    obtain ⟨y,t⟩ := fill d
    exact ⟨y,claim y t⟩

/-- A genuine move when White still has a vacant square; any extra
    white stones are simply ignored by the simulated defence. -/
theorem noPass {A : Board X → Prop} (mono : BlackMono A) (d : Defends A) :
    ∃ I : Board X → Prop, I (fun _ => free) ∧
      (∀ p, I p → ¬ A p) ∧
      (∀ p, I p → ∀ x, p x = free → ∃ q, I q ∧ Full p x q) := by
  obtain ⟨J,h⟩ := d
  refine ⟨fun r => ∃ p, J p ∧ Extra p r,?_,?_,?_⟩
  · exact ⟨_,h.empty,fun _ => .inl rfl⟩
  · rintro r ⟨p,hp,a⟩ ar
    apply h.safe p hp
    refine mono r p ?_ ar
    intro i hi
    rcases a i with hv | hv
    · exact hv.symm.trans hi
    · cases hi.symm.trans hv.2
  · rintro r ⟨p,hp,a⟩ x e
    have u : p x = free := by
      rcases a x with z | z
      · exact z.symm.trans e
      · exact z.1
    obtain ⟨q,hq,t⟩ := h.play p hp x u
    obtain ⟨s,v,w⟩ := realReply a t e
    exact ⟨s,⟨q,hq,v⟩,w⟩

#print axioms noPass
end Relay

