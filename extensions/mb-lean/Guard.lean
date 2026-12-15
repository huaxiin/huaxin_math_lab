module
public import Packet
@[expose] public section

/-! Local inference rules for positive (White) decisions. -/
namespace Contacts

def renameRel (p : Nat → Nat) (g h : Game) :=
  ∀ e ∈ h, ∃ d ∈ g, ∀ i, Has d i → Has e (p i)

theorem hold_rename {g h k} {p : Nat → Nat}
    (inv : ∀ i, p (p i) = i) (r : renameRel p g h) (s : Hold k g) : Hold k h := by
  induction k generalizing g h with
  | zero =>
    intro hz
    obtain ⟨d,hd,u⟩ := r 0 hz
    have z := sub_zero (e:=d) (fun i hi => False.elim (not_has_zero (u i hi)))
    exact hold_now s (z ▸ hd)
  | succ k ih =>
    constructor
    · exact hold_now (ih r (hold_down s))
    intro b
    obtain ⟨w,ne,t⟩ := s.2 (p b)
    have wn : p w ≠ b := by
      intro h
      exact ne ((inv w).symm.trans (congrArg p h))
    refine ⟨p w,wn,ih ?_ t⟩
    intro e he
    obtain ⟨a,ha,na,rfl⟩ := (mem_turn wn).mp he
    obtain ⟨d,hd,m⟩ := r a ha
    refine ⟨_, (mem_turn ne).mpr ⟨d,hd,fun h => na (m w h),rfl⟩,?_⟩
    intro i hi
    obtain ⟨hd,ni⟩ := has_cut.mp hi
    exact has_cut.mpr ⟨m i hd,fun h => ni ((inv i).symm.trans (congrArg p h))⟩

def sw (a b i : Nat) := if i = a then b else if i = b then a else i
theorem sw_inv (a b i) : sw a b (sw a b i) = i := by
  by_cases ha : i = a
  · subst i; by_cases h : a = b <;> simp_all [sw]
  · by_cases hb : i = b
    · subst i; simp [sw,ha]
    · simp [sw,ha,hb]

def Answer (g : Game) (b : Nat) := ∃ w, w ≠ b ∧ Safe (turn g b w)

/-- A checked b covers x whenever every target containing x also contains b. -/
theorem weaker {g b x} (ans : Answer g b)
    (dom : ∀ e ∈ g, Has e x → Has e b) : Answer g x := by
  obtain ⟨w,n,s⟩ := ans
  let p := sw b x
  have inv := sw_inv b x
  have px : p x = b := by
    by_cases h : x = b <;> simp [p,sw,h]
  have nw : p w ≠ x := fun h => n ((inv w).symm.trans ((congrArg p h).trans px))
  refine ⟨p w,nw,fun k => hold_rename inv ?_ (s k)⟩
  intro e he
  obtain ⟨d,hd,neg,rfl⟩ := (mem_turn nw).mp he
  have nd : ¬Has d w := by
    intro h
    apply neg
    by_cases hw : w = x
    · subst w; rw [px]; exact dom d hd h
    · simpa [p,sw,n,hw] using h
  refine ⟨_,(mem_turn n).mpr ⟨d,hd,nd,rfl⟩,?_⟩
  intro i hi
  obtain ⟨hi,nb⟩ := has_cut.mp hi
  apply has_cut.mpr
  constructor
  · by_cases h : i = x
    · subst i; change Has d (p x); rw [px]; exact dom d hd hi
    · simpa [sw,nb,h] using hi
  · exact fun h => nb ((inv i).symm.trans ((congrArg p h).trans px))

theorem from_answers {g : Game} (a : ∀ b, Answer g b) : Safe g := by
  have nz : 0 ∉ g := by
    intro h
    obtain ⟨_,_,s⟩ := a 0
    exact hold_now (s 0) (mem_W.mpr ⟨mem_B.mpr ⟨0,h,cut_zero _⟩, not_has_zero⟩)
  intro k
  cases k with
  | zero => exact nz
  | succ k =>
    refine ⟨nz,fun b => ?_⟩
    obtain ⟨w,n,s⟩ := a b
    exact ⟨w,n,s k⟩

theorem stays_out {z g b w} (p : ¬ Has (support g) z) :
    ¬ Has (support (turn g b w)) z := by
  intro h
  obtain ⟨e,he,t⟩ := has_support.mp h
  obtain ⟨d,hd,rfl⟩ := mem_B.mp (mem_W.mp he).1
  exact p (has_support.mpr ⟨d,hd,(has_cut.mp t).1⟩)

/-- Add a private protective pair to any safe residual game. -/
theorem pair_safe {x y g} (xy : x ≠ y) (nx : ¬ Has (support g) x)
    (ny : ¬ Has (support g) y) (safe : Safe g) :
    Safe ((bit x ||| bit y)::g) := by
  let e := bit x ||| bit y
  have ex : Has e x := has_or.mpr (.inl (has_bit.mpr rfl))
  have ey : Has e y := has_or.mpr (.inr (has_bit.mpr rfl))
  have nz : e ≠ 0 := fun h => not_has_zero (h ▸ ex : Has 0 x)
  have next : ∀ b, b ≠ x → b ≠ y → cut b e = e := by
    intro b u v
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    change Has (cut b e) i ↔ Has e i
    rw [has_cut]
    exact ⟨And.left,fun h => ⟨h,by
      intro c; subst i
      rcases has_or.mp h with q|q
      · exact u (has_bit.mp q).symm
      · exact v (has_bit.mp q).symm⟩⟩
  have base : 0 ∉ e::g := by simp [Ne.symm nz,hold_now (safe 0)]
  intro k
  induction k generalizing g with
  | zero => exact base
  | succ k ih =>
    refine ⟨base,fun b => ?_⟩
    by_cases bx : b=x
    · subst b
      refine ⟨y,Ne.symm xy,?_⟩
      have a := (has_cut (e:=e)).mpr ⟨ey,Ne.symm xy⟩
      change Hold k (takeW (cut x e :: takeB g x) y)
      rw [pass_b nx]
      have p : takeW (cut x e :: g) y = takeW g y := by
        unfold Has at a; simp [takeW,a]
      rw [p,pass_w ny]; exact safe k
    by_cases by' : b=y
    · subst b
      refine ⟨x,xy,?_⟩
      have a := (has_cut (e:=e)).mpr ⟨ex,xy⟩
      change Hold k (takeW (cut y e :: takeB g y) x)
      rw [pass_b ny]
      have p : takeW (cut y e :: g) x = takeW g x := by
        unfold Has at a; simp [takeW,a]
      rw [p,pass_w nx]; exact safe k
    obtain ⟨w,n,s⟩ := uniform_reply safe b
    refine ⟨w,n,?_⟩
    change Hold k (takeW (cut b e :: takeB g b) w)
    rw [next b bx by']
    by_cases hw : Has e w
    · have t : takeW (e :: takeB g b) w = turn g b w := by
        simp [takeW,turn,Has] at hw ⊢; simp [hw]
      rw [t]; exact s k
    · have t : takeW (e :: takeB g b) w = e :: turn g b w := by
        simp [takeW,turn,Has] at hw ⊢; simp [hw]
      rw [t]
      exact ih (stays_out nx) (stays_out ny) s (by simp [Ne.symm nz,hold_now (s 0)])

end Contacts
