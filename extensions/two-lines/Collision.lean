import Critical

/- The two windows share just one square.  All observations are made
   immediately before a black move, including the empty position. -/
open Relay Relay.Mark
namespace Threats.Correlation
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}
variable {g h a b : List X} {x y z : X}

def meet (g h : List X) (x : X) :=
  x ∈ g ∧ x ∈ h ∧ ∀ i, i ∈ g → i ∈ h → i=x

def visible (I : Board X → Prop) (t : Pattern X) (R : X → Prop) :=
  ∃ p, I p ∧ ∀ i ∈ t.scope, R i → one p t.req i

/-- Each window seen on its own is feasible, and even any pair of points
    from opposite sides is feasible, but all conditions together are not. -/
structure Joint (I : Board X → Prop) (g h : List X) (t : Pattern X) : Prop where
  within : ∀ i ∈ t.scope, i ∈ g ∨ i ∈ h
  impossible : ∀ p, I p → ¬ Holds t p
  first : visible I t (fun i => i ∈ g)
  second : visible I t (fun i => i ∈ h)
  pair : ∀ u ∈ g, ∀ v ∈ h, visible I t (fun i => i=u ∨ i=v)

def coupled (I : Board X → Prop) (g h : List X) := ∃ t, Joint I g h t

theorem swap (k : coupled I g h) : coupled I h g := by
  obtain ⟨t,v⟩ := k
  refine ⟨t,fun i hi => (v.within _ hi).symm,v.impossible,v.second,v.first,?_⟩
  intro u hu w hw
  obtain ⟨p,hp,f⟩ := v.pair w hw u hu
  exact ⟨p,hp,fun i hi z => f i hi z.symm⟩

theorem sep (_u : Core I g a) (v : Core I h b) (m : meet g h x) (i) (hi : i ∈ g) :
    ((i ∈ a ∨ i ∈ b) ∧ i≠x) → eraseReq a x i := by
  rintro ⟨z,w⟩
  exact ⟨z.resolve_right (fun d => w (m.2.2 i hi (v.sub i d))),w⟩

theorem need (u : Core I g a) {p q : Board X}
    (hq : I q) (r : Turn p x q) (f : fits p g (eraseReq a x)) :
    ∃ i ∈ g, i≠x ∧ New p q i := by
  apply Classical.byContradiction
  intro no
  apply u.miss
  refine ⟨q,hq,?_⟩
  intro i hi
  by_cases e : i=x
  · subst i; simp [one,r.attack]
  have r' := (r.rest i e).resolve_right (fun k => no ⟨i,hi,e,k⟩)
  exact ⟨fun w => (f i hi).1 (r'.symm.trans w),fun t => r'.trans ((f i hi).2 ⟨t,e⟩)⟩

theorem dualMiss (c : Closed bad I) (u : Core I g a) (v : Core I h b)
    (m : meet g h x) {p : Board X} (hp : I p)
    (f : fits p g (eraseReq a x)) (r : fits p h (eraseReq b x)) : False := by
  cases e : p x with
  | white => exact (f _ m.1).1 e
  | black =>
    apply u.miss
    refine ⟨p,hp,?_⟩
    intro i hi
    by_cases n : i=x
    · subst i; simp [one,e]
    exact ⟨(f i hi).1, fun k => (f i hi).2 ⟨k,n⟩⟩
  | free =>
    obtain ⟨q,hq,t⟩ := c.play p hp x e
    obtain ⟨i,ig,ne,ni⟩ := need u hq t f
    obtain ⟨j,jh,_,nj⟩ := need v hq t r
    exact ne (m.2.2 i ig ((t.unique i j ni nj).symm ▸ jh))

def edgeOut (I : Board X → Prop) (g a h : List X) :=
  ∃ y ∈ a, ∃ z ∈ h, z ∉ g ∧ excludes I y z

/-- If a critical square y of g has a forced mate z outside g, use the
    smaller support g plus z.  Its two-point tests pass by matching. -/
theorem mateCase (c : Closed bad I) (u : Core I g a) (m : meet g h x)
    (e : edgeOut I g a h) : coupled I g h := by
  obtain ⟨y,ya,z,zh,zg,pair⟩ := e
  have yg := u.sub _ ya
  have ny : z ≠ y := fun eq => zg (eq.symm ▸ yg)
  let t : Pattern X := ⟨z::g,eraseReq a y⟩
  have zfree : ¬ t.req z := fun k => zg (u.sub z k.1)
  obtain ⟨p,hp,f⟩ := u.release y ya
  have togetherZ (i) (ig : i ∈ g) :
      ∃ q, I q ∧ one q t.req i ∧ one q t.req z := by
    by_cases ne : i=y
    · subst i
      exact ⟨_, c.empty, ⟨by simp,fun k => False.elim (k.2 rfl)⟩,
           by simp,fun k => False.elim (zfree k)⟩
    have no : ¬ excludes I i z := fun a => ne (matching c (flip a) (flip pair))
    obtain ⟨q,hq,u',v'⟩ := together no
    exact ⟨q,hq,⟨by simp [u'],fun _ => u'⟩,by simp [v'],fun _ => v'⟩
  refine ⟨t,?_,?_,⟨p,hp,fun i _ hi => f i hi⟩,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|k
    · exact .inr zh
    exact .inl k
  · intro q hq k
    have fit : fits q g (eraseReq a y) := fun i hi => k i (List.mem_cons_of_mem _ hi)
    have fz := (k z List.mem_cons_self).1
    cases ey : q y with
    | white => exact (fit y yg).1 ey
    | black => exact fz (forced c pair hq ey)
    | free =>
      obtain ⟨r,hr,s⟩ := c.play q hq y ey
      obtain ⟨i,ig,_,nw⟩ := need u hr s fit
      have rz := forced c pair hr s.attack
      have w := (s.rest z ny).resolve_left (fun b => fz (b.symm.trans rz))
      exact zg (s.unique i z nw w ▸ ig)
  · obtain ⟨q,hq,k,r⟩ := togetherZ x m.1
    refine ⟨q,hq,?_⟩
    intro i hi ih
    rcases List.mem_cons.mp hi with e|ig
    · exact e.symm ▸ r
    exact (m.2.2 i ig ih).symm ▸ k
  · intro i ig j jh
    by_cases jg : j ∈ g
    · refine ⟨p,hp,?_⟩
      intro l _ r
      rcases r with rfl|rfl
      · exact f _ ig
      exact f _ jg
    obtain ⟨q,hq,k,r⟩ := togetherZ i ig
    refine ⟨q,hq,?_⟩
    intro l hl eq
    rcases eq with rfl|rfl
    · exact k
    exact ((List.mem_cons.mp hl).resolve_right jg).symm ▸ r

theorem collision (c : Closed bad I) (m : meet g h x)
    (kx : critical I g x) (lx : critical I h x) : coupled I g h := by
  obtain ⟨a,u,ax⟩ := kx
  obtain ⟨b,v,bx⟩ := lx
  have n : meet h g x := ⟨m.2.1,m.1,fun i r s => m.2.2 i s r⟩
  by_cases e : edgeOut I g a h
  · exact mateCase c u m e
  by_cases d : edgeOut I h b g
  · exact swap (mateCase c v n d)
  let t : Pattern X := ⟨g++h,fun i => (i ∈ a ∨ i ∈ b) ∧ i≠x⟩
  obtain ⟨p,hp,f⟩ := u.release x ax
  obtain ⟨q,hq,f'⟩ := v.release x bx
  have vp (i) (hi : i ∈ g) : one p t.req i :=
    ⟨(f _ hi).1,fun z => (f _ hi).2 (sep u v m i hi z)⟩
  have vq (i) (hi : i ∈ h) : one q t.req i :=
    ⟨(f' _ hi).1,fun z => (f' _ hi).2 (sep v u n i hi ⟨z.1.symm,z.2⟩)⟩
  refine ⟨t,fun _ hi => List.mem_append.mp hi,?_,⟨p,hp,fun i _ => vp i⟩,
      ⟨q,hq,fun i _ => vq i⟩,?_⟩
  · intro r hr k
    apply dualMiss c u v m hr
    · intro i hi
      have z := k i (List.mem_append_left _ hi)
      exact ⟨z.1,fun a => z.2 ⟨.inl a.1,a.2⟩⟩
    intro i hi
    have z := k i (List.mem_append_right _ hi)
    exact ⟨z.1,fun a => z.2 ⟨.inr a.1,a.2⟩⟩
  intro i ig j jh
  by_cases jg : j ∈ g
  · exact ⟨p,hp,fun l _ k => vp l (k.elim (fun b => b.symm ▸ ig) (fun b => b.symm ▸ jg))⟩
  by_cases ih : i ∈ h
  · exact ⟨q,hq,fun l _ k => vq l (k.elim (fun b => b.symm ▸ ih) (fun b => b.symm ▸ jh))⟩
  by_cases r : excludes I i j
  · have ni : ¬ t.req i := fun z => e ⟨i,(sep u v m i ig z).1,j,jh,jg,r⟩
    have nj : ¬ t.req j := fun z => d ⟨j,(sep v u n j jh ⟨z.1.symm,z.2⟩).1,i,ig,ih,flip r⟩
    refine ⟨_,c.empty,?_⟩
    intro l _ k
    rcases k with rfl|rfl
    · exact ⟨by simp,fun z => False.elim (ni z)⟩
    exact ⟨by simp,fun z => False.elim (nj z)⟩
  obtain ⟨w,hw,l,t'⟩ := together r
  refine ⟨w,hw,?_⟩
  intro a _ k
  rcases k with rfl|rfl
  · exact ⟨by simp [l],fun _ => l⟩
  exact ⟨by simp [t'],fun _ => t'⟩

#print axioms collision
end Threats.Correlation

