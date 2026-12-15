module
public import Site
@[expose] public section

namespace Contacts
theorem del_ref (g w) : Refines g (takeW g w) :=
  fun _ h => ⟨_,(mem_W.mp h).1,sub_refl _⟩

theorem force_real {g} (no : ¬Safe g) (alive : 0 ∉ g) :
    ∃ b, Has (support g) b ∧ ∀ w, ¬Safe (turn g b w) := by
  have ex : ∃ j, Has (support g) j := by
    cases g with
    | nil => exact False.elim (no empty_safe)
    | cons x l =>
      obtain ⟨i,h⟩ := Nat.exists_testBit_of_ne_zero
          (show x ≠ 0 by intro z; subst x; exact alive List.mem_cons_self)
      exact ⟨i,has_support.mpr ⟨x,List.mem_cons_self,h⟩⟩
  apply Classical.byContradiction
  intro deny
  apply no
  apply from_answers
  have localWin : ∀ b, Has (support g) b → Answer g b := by
    intro b hb
    apply Classical.byContradiction
    intro de
    apply deny
    refine ⟨b,hb,fun w s => ?_⟩
    by_cases h : w=b
    · subst w
      apply de
      refine ⟨b+1,Nat.succ_ne_self _,?_⟩
      rw [turn,pass_w (not_black_bit g b)] at s
      exact safe_mono (del_ref _ _) s
    · exact de ⟨w,h,s⟩
  intro b
  by_cases hb : Has (support g) b
  · exact localWin b hb
  obtain ⟨j,hj⟩ := ex
  exact weaker (localWin j hj) (fun e he q => False.elim (hb (has_support.mpr ⟨e,he,q⟩)))

theorem cut_or (b x y) : cut b (x ||| y) = cut b x ||| cut b y := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Has (cut b (x ||| y)) i ↔ Has (cut b x ||| cut b y) i
  simp only [has_cut,has_or,or_and_right]

theorem keep_bit {b z} (n : b ≠ z) : cut b (bit z) = bit z := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Has (cut b (bit z)) i ↔ Has (bit z) i
  simp only [has_cut,has_bit]
  exact ⟨And.left,by rintro rfl; exact ⟨rfl, Ne.symm n⟩⟩

theorem tag_black (l : Game) {z b} (n : b ≠ z) :
    takeB (withTag l z) b = withTag (takeB l b) z := by
  simp [takeB,withTag,List.map_map,Function.comp_def,cut_or,keep_bit n]
theorem tag_white (l : Game) {z w} (n : w ≠ z) :
    takeW (withTag l z) w = withTag (takeW l w) z := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    by_cases q : Has e w
    · have k : Has (e ||| bit z) w := has_or.mpr (.inl q)
      unfold Has at q k
      simpa [withTag,takeW,q,k] using ih
    · have k : ¬Has (e ||| bit z) w := by simp [q,Ne.symm n]
      have q' := Bool.eq_false_iff.mpr q
      have k' := Bool.eq_false_iff.mpr k
      simp only [withTag,takeW,List.map_cons,List.filter_cons, k',q',Bool.not_false,
        ite_true,List.cons.injEq,true_and]
      exact ih

theorem eat_tag (l : Game) (z : Nat) :
    takeB (withTag l z) z = takeB l z := by
  have q : cut z (bit z) = 0 := by simp [cut]
  simp [takeB,withTag,List.map_map,Function.comp_def,cut_or,q]

theorem kill_tag (l : Game) (z : Nat) : takeW (withTag l z) z = [] := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    have h : Has (e ||| bit z) z := by simp
    unfold Has at h
    simp [takeW,withTag,h]

namespace Pos
def must (s : Pos) := s.g ++ s.l
def port (s : Pos) := s.g ++ withTag s.l 32
def weak (s : Pos) := ¬Safe s.must
def robust (s : Pos) := ∀ w, (s.white w).weak
def failed (s : Pos) := ¬Safe s.g
def full (s : Pos) := ¬Safe s.port

theorem must_black (s : Pos) (b) : (s.black b).must = takeB s.must b :=
  (takeB_join ..).symm
theorem must_white (s : Pos) (w) : (s.white w).must = takeW s.must w :=
  (takeW_join ..).symm
theorem port_black (s : Pos) {b} (h : b ≠ 32) : (s.black b).port = takeB s.port b := by
  unfold port; rw [takeB_join,tag_black _ h]; rfl
theorem port_white (s : Pos) {w} (h : w ≠ 32) : (s.white w).port = takeW s.port w := by
  unfold port; rw [takeW_join,tag_white _ h]; rfl
theorem open_tag (s : Pos) : takeB s.port 32 = s.must := by
  rw [port,takeB_join,eat_tag,pass_b s.no_g,pass_b s.no_l]; rfl
theorem off_tag (s : Pos) : takeW s.port 32 = s.g := by
  rw [port,takeW_join,kill_tag,pass_w s.no_g,List.append_nil]

theorem must_refines (s : Pos) : Refines s.must s.port := by
  refine join_refines (refine_refl _) ?_
  intro d hd
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  exact ⟨u,hu,fun i h => has_or.mpr (.inl h)⟩

theorem full_weak {s : Pos} (p : s.full) : s.weak :=
  fun h => p (safe_mono s.must_refines h)
theorem robust_full {s : Pos} (h : s.robust) : s.full := by
  intro q
  obtain ⟨w,_,z⟩ := uniform_reply q 32
  rw [turn,open_tag,←must_white] at z
  exact h w z
theorem loss_robust {s : Pos} (h : 0 ∈ s.l) : s.robust := by
  intro w p
  apply hold_now (p 0)
  rw [must_white]
  exact mem_W.mpr ⟨List.mem_append_right _ h,not_has_zero⟩

theorem push_dead {s : Pos} (a : 0 ∉ s.g) (p : s.failed) :
    ∃ b, Has s.weight b ∧ (s.black b).failed ∧ ∀ w, ((s.black b).white w).failed := by
  obtain ⟨b,h,k⟩ := force_real p a
  obtain ⟨e,m,v⟩ := has_support.mp h
  refine ⟨b,has_support.mpr ⟨e,List.mem_append_left _ m,v⟩,?_,k⟩
  intro ok
  exact k 32 (safe_mono (del_ref _ _) ok)

theorem push_fragile {s : Pos} (a : 0 ∉ s.g) (p : s.full) (f : ¬s.robust) :
    ∃ b, Has s.weight b ∧ (s.black b).failed ∧ ∀ w, ((s.black b).white w).full := by
  have av : 0 ∉ s.port := by
    intro h
    rcases List.mem_append.mp h with m|m
    · exact a m
    obtain ⟨e,_,z⟩ := List.mem_map.mp m
    exact not_has_zero (z ▸ (show Has (e ||| bit 32) 32 by simp) : Has 0 32)
  obtain ⟨b,h,k⟩ := force_real p av
  have n : b ≠ 32 := by
    rintro rfl
    apply f
    intro w hw
    apply k w
    rw [turn,open_tag,←must_white]
    exact hw
  have r : Has s.weight b := by
    obtain ⟨e,m,v⟩ := has_support.mp h
    rcases List.mem_append.mp m with m|m
    · exact has_support.mpr ⟨e,List.mem_append_left _ m,v⟩
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact has_support.mpr ⟨t,List.mem_append_right _ mt,
      (has_or.mp v).resolve_right (fun x => n (has_bit.mp x).symm)⟩
  have fail : (s.black b).failed := by
    intro ok
    apply k 32
    rw [turn,←port_black _ n,off_tag]
    exact ok
  refine ⟨b,r,fail,fun w hw => ?_⟩
  by_cases e : w=32
  · subst w
    rw [pass] at hw
    have ok := safe_mono (del_ref _ 32) hw
    rw [off_tag] at ok
    exact fail ok
  · apply k w
    rwa [turn,←port_black _ n,←port_white _ e]

theorem push_weak {s : Pos} (a : 0 ∉ s.g) (l : 0 ∉ s.l) (p : s.weak) :
    ∃ b, Has s.weight b ∧ (s.black b).robust := by
  obtain ⟨b,h,k⟩ := force_real p (by simp [must,a,l])
  refine ⟨b,h,fun w hw => k w ?_⟩
  rwa [turn,←must_black,←must_white]

end Pos
end Contacts
