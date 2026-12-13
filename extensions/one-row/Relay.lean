import Init

/- The interface between local certificates. The colours in a position
   describe a board immediately before a black move. Passing is initially
   allowed only for White. The last theorem removes this convention. -/
namespace Relay
universe u v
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

theorem Turn.keep {p q : Board X} {x : X} (h : Turn p x q)
    (y : X) (c : p y = black) : q y = black := by
  by_cases e : y = x
  · exact e.symm ▸ h.attack
  rcases h.rest y e with a | a
  · exact a.trans c
  · have t := a.1.symm.trans c
    cases t

theorem Turn.atMost {p q : Board X} {x : X} (h : Turn p x q)
    {y : Y} (f : Y → X) (hf : ∀ a b, f a = f b → a = b) (he : f y = x) :
    Turn (p ∘ f) y (q ∘ f) := by
  subst x
  refine ⟨h.legal, h.attack, ?_, ?_⟩
  · intro z hz
    exact h.rest (f z) (fun e => hz (hf z y e))
  · intro i j a b
    exact hf i j (h.unique _ _ a b)

def real (p : Board (Option X)) : Board X := fun x => p (some x)
def extended (A S : Board X → Prop) (p : Board (Option X)) : Prop :=
  A (real p) ∨ (p none = black ∧ S (real p))

theorem needWhite {A S : Board X → Prop} {I}
    (h : Closed (extended A S) I) (m : BlackMono S)
    (p : Board (Option X)) (hp : I p) (s : S (real p)) : p none = white := by
  cases e : p none with
  | white => rfl
  | black => exact False.elim (h.safe p hp (.inr ⟨e,s⟩))
  | free =>
    obtain ⟨q,hq,t⟩ := h.play p hp none e
    exact False.elim (h.safe q hq (.inr ⟨t.attack,
      m _ _ (fun i => t.keep (some i)) s⟩))

def Sync (a b : Mark) : Prop :=
  (a = free ∧ b = free) ∨ (a = white ∧ b = black) ∨ (a = black ∧ b = white)

theorem Sync.flip {a b : Mark} (h : Sync a b) : Sync b a := by
  rcases h with ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩
  · exact .inl ⟨s,r⟩
  · exact .inr (.inr ⟨s,r⟩)
  · exact .inr (.inl ⟨s,r⟩)

theorem Sync.otherFree {a b : Mark} (h : Sync a b) (e : a = free) : b = free := by
  subst a
  simp [Sync] at h
  exact h

def combine (p : Board (Option X)) (q : Board (Option Y)) : Board (X ⊕ Y)
  | .inl i => p (some i)
  | .inr j => q (some j)

theorem stepLeft {p p' : Board (Option X)} {q q' : Board (Option Y)} {x : X}
    (a : Turn p (some x) p')
    (b : q' = q ∨ (New p p' none ∧ Turn q none q')) :
    Turn (combine p q) (.inl x) (combine p' q') := by
  have between (i : X) (j : Y) (u : New p p' (some i)) (v : New q q' (some j)) : False := by
    rcases b with e | ⟨t,_⟩
    · subst q'
      cases v.1.symm.trans v.2
    · cases a.unique _ _ u t
  refine ⟨a.legal, a.attack, ?_, ?_⟩
  · intro y hy
    cases y with
    | inl i => exact a.rest _ (fun e => hy (congrArg Sum.inl (Option.some.inj e)))
    | inr j =>
      rcases b with e | ⟨_,t⟩
      · subst q'; exact .inl rfl
      · exact t.rest _ (by simp)
  · intro i j u v
    cases i with
    | inl k =>
      cases j with
      | inl l => exact congrArg Sum.inl (Option.some.inj (a.unique _ _ u v))
      | inr l => exact False.elim (between k l u v)
    | inr k =>
      cases j with
      | inl l => exact False.elim (between l k v u)
      | inr l =>
        rcases b with e | ⟨_,t⟩
        · subst q'
          cases u.1.symm.trans u.2
        · exact congrArg Sum.inr (Option.some.inj (t.unique _ _ u v))

theorem moveLeft {F S : Board X → Prop} {G T : Board Y → Prop} {I J}
    (a : Closed (extended F S) I) (b : Closed (extended G T) J)
    (p : Board (Option X)) (q : Board (Option Y))
    (ip : I p) (jq : J q) (s : Sync (p none) (q none))
    (x : X) (e : p (some x) = free) :
    ∃ p' q', I p' ∧ J q' ∧ Sync (p' none) (q' none) ∧
      Turn (combine p q) (.inl x) (combine p' q') := by
  obtain ⟨p',ip',tp⟩ := a.play p ip (some x) e
  rcases tp.rest none (by simp) with h | h
  · exact ⟨p',q,ip',jq,h.symm ▸ s,stepLeft tp (.inl rfl)⟩
  · obtain ⟨q',jq',tq⟩ := b.play q jq none (s.otherFree h.1)
    exact ⟨p',q',ip',jq',.inr (.inl ⟨h.2,tq.attack⟩),stepLeft tp (.inr ⟨h,tq⟩)⟩

def swap : X ⊕ Y → Y ⊕ X
  | .inl x => .inr x
  | .inr y => .inl y

theorem swapInj (i j : X ⊕ Y) (h : swap i = swap j) : i = j := by
  cases i <;> cases j <;> simp [swap] at h ⊢ <;> exact h

theorem swapCombine (p : Board (Option X)) (q : Board (Option Y)) :
    combine q p ∘ swap = combine p q := by
  funext z
  cases z <;> rfl

def joined (F S : Board X → Prop) (G T : Board Y → Prop)
    (z : Board (X ⊕ Y)) : Prop :=
  F (z ∘ Sum.inl) ∨ G (z ∘ Sum.inr) ∨ (S (z ∘ Sum.inl) ∧ T (z ∘ Sum.inr))

/-- Each auxiliary vertex may support arbitrarily many crossing segments.
    No order of visits, or alternation between the two sides, is required. -/
theorem relay {F S : Board X → Prop} {G T : Board Y → Prop}
    (ms : BlackMono S) (mt : BlackMono T)
    (a : Defends (extended F S)) (b : Defends (extended G T)) :
    Defends (joined F S G T) := by
  obtain ⟨I,ai⟩ := a
  obtain ⟨J,bj⟩ := b
  refine ⟨fun z => ∃ p q, I p ∧ J q ∧ Sync (p none) (q none) ∧ z = combine p q, ?_, ?_, ?_⟩
  · refine ⟨fun _ => free,fun _ => free,ai.empty,bj.empty,.inl ⟨rfl,rfl⟩,?_⟩
    funext i; cases i <;> rfl
  · rintro _ ⟨p,q,ip,jq,s,rfl⟩ bad
    rcases bad with u | u | ⟨u,v⟩
    · exact ai.safe p ip (.inl u)
    · exact bj.safe q jq (.inl u)
    · have c := needWhite ai ms p ip u
      have d := needWhite bj mt q jq v
      simp [Sync,c,d] at s
  · rintro _ ⟨p,q,ip,jq,s,rfl⟩ z hz
    cases z with
    | inl x =>
      obtain ⟨p',q',ip',jq',s',r⟩ := moveLeft ai bj p q ip jq s x hz
      exact ⟨_,⟨p',q',ip',jq',s',rfl⟩,r⟩
    | inr y =>
      obtain ⟨q',p',jq',ip',s',r⟩ := moveLeft bj ai q p jq ip s.flip y hz
      have tr := r.atMost (y := Sum.inr y) swap swapInj rfl
      rw [swapCombine,swapCombine] at tr
      exact ⟨_,⟨p',q',ip',jq',s'.flip,rfl⟩,tr⟩

#print axioms relay

/-- A certified position can be played on a subset of its cells. Only
    goals that are witnessed in that subset have to be transferred. -/
theorem restrict {A : Board X → Prop} {B : Board Y → Prop}
    (f : Y → X) (inj : ∀ i j, f i = f j → i = j)
    (cover : ∀ p, B (p ∘ f) → A p) (a : Defends A) : Defends B := by
  obtain ⟨I,h⟩ := a
  refine ⟨fun z => ∃ p, I p ∧ z = p ∘ f, ?_, ?_, ?_⟩
  · exact ⟨_,h.empty,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩ u
    exact h.safe p hp (cover p u)
  · rintro _ ⟨p,hp,rfl⟩ x hx
    obtain ⟨q,hq,t⟩ := h.play p hp (f x) hx
    exact ⟨_,⟨q,hq,rfl⟩,t.atMost f inj rfl⟩

def spread (A : D → Board X → Prop) (p : Board (D × X)) : Prop :=
  ∃ i, A i (fun x => p (i,x))

/-- Simultaneous play on arbitrarily many disjoint copies. -/
theorem simultaneous (A : D → Board X → Prop)
    (a : ∀ i, Defends (A i)) : Defends (spread A) := by
  classical
  refine ⟨fun p => ∀ i, ∃ I, Closed (A i) I ∧ I (fun x => p (i,x)), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨I,h⟩ := a i
    exact ⟨I,h,h.empty⟩
  · rintro p hp ⟨i,u⟩
    obtain ⟨I,h,hi⟩ := hp i
    exact h.safe _ hi u
  · rintro p hp ⟨i,x⟩ e
    obtain ⟨I,h,hi⟩ := hp i
    obtain ⟨q,hq,t⟩ := h.play _ hi x e
    let u : Board (_ × _) := fun z => if z.1 = i then q z.2 else p z
    refine ⟨u,?_,e,?_,?_,?_⟩
    · intro j
      by_cases eq : j = i
      · subst j; exact ⟨I,h,by simpa [u] using hq⟩
      · simpa [u,eq] using hp j
    · simpa [u] using t.attack
    · rintro ⟨j,y⟩ hxy
      by_cases eq : j = i
      · subst j
        have ne : y ≠ x := by intro c; subst y; exact hxy rfl
        simpa [u,New] using t.rest y ne
      · exact .inl (by simp [u,eq])
    · rintro ⟨j,y⟩ ⟨k,z⟩ h₁ h₂
      have ej : j = i := by
        apply Classical.byContradiction; intro he
        have a := h₁.2
        simp [u,he,h₁.1] at a
      have ek : k = i := by
        apply Classical.byContradiction; intro he
        have a := h₂.2
        simp [u,he,h₂.1] at a
      subst j; subst k
      have yz := t.unique y z (by simpa [New,u] using h₁) (by simpa [New,u] using h₂)
      rw [yz]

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

#print axioms restrict
#print axioms simultaneous
#print axioms noPass
end Relay

