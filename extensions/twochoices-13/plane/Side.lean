import ToolsThin
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b z p q : X}
variable (r : Rule T) {B W : SetOf X}

/-- Two special points form a free 2-cycle. Every other cycle contains
    a particular loan a. No shape is assumed for that other cycle. -/
structure Side (T : Board X) (k : Nat) (x y a : X) : Prop where
  first : T.loose k x
  second : T.loose k y
  third : T.loan k a
  uv : T.duo k x y
  rem : ∀ A, T.Ring k A → ¬ A x → A a

theorem Block.side (t : T.Block k x y a b) : T.Side k x y a :=
  ⟨t.first,t.second,t.third,t.uv,fun _ d g => (t.still d g).1⟩

theorem Side.rev (t : T.Side k x y a) : T.Side k y x a := by
  refine ⟨t.second,t.first,t.third,duoSymm t.uv,?_⟩
  intro A v g
  apply t.rem _ v
  intro ax
  obtain ⟨z,w,u⟩ := v.next _ ax
  have e := T.uniqueIn t.first.1 ⟨v.on _ ax,v.on _ w,u⟩ (mate t.uv)
  exact g (e ▸ w)

theorem Side.live (t : T.Side k x y a) (s : r.inv B W) (c : T.clear k W)
    (near0 : near B (T.L k)) (u : B x) : ¬ B a := by
  obtain ⟨S,d,e⟩ := survives r s (T.spans (T.site t.first.1.1)) c near0
  exact e _ (t.rem S d (fun h => e _ h u))

theorem Side.need (t : T.Side k x y a) (s : r.inv B W) (c : T.clear k W)
    (few : early B) (u : B x) : ¬ T.clear (T.home k a) W := by
  intro w
  obtain ⟨v,d⟩ := playDebt r few s c t.third (t.live r s c few.nearAny u) w
  exact t.live r v d (few.nearAny.add (T.site t.third.1)) (.inr u) (.inl rfl)

theorem Side.exit (t : T.Side k x y a) (n : ¬owner r k x) :
    start r x≠x ∧ T.L (T.home k a) (start r x) := by
  have s := t.need r (begins r x).2 (clearMore (vacant _) n) early1 (.inl rfl)
  apply Classical.byContradiction
  intro no
  exact s (clearMore (vacant _) no)

theorem Side.exterior (t : T.Side k x y a) (v : T.Side j x z p) (kj : k≠j) :
    ¬T.L j a :=
  fun h => kj (T.linear (T.site t.first.1.1) (T.site t.third.1)
    (T.site v.first.1.1) h (differentRoles t.first t.third))

theorem Side.miss (t : T.Side k x y a) (v : T.Side j x z p) (kj : k≠j) :
    ¬T.L j y :=
  fun h => kj (T.linear (T.site t.first.1.1) (T.site t.second.1.1)
    (T.site v.first.1.1) h t.uv.1)

/-- If Black x is answered in j, then the mandatory target R_a is
    hit at z. Its own core response r_a must be off j. -/
theorem Side.off (t : T.Side k x y a) (v : T.Side j x z p) (kj : k≠j)
    (n : ¬owner r k x) (m : owner r j x) :
    T.L (T.home k a) z ∧ ¬T.L j (start r a) := by
  have u := (t.exit r n).2
  rw [follows v.first.1 v.uv (begins r x).1.1 m] at u
  refine ⟨u,fun e => ?_⟩
  have eq := T.linear u (strongReply r (debt t.third).2).1.2.1
    (T.site v.second.1.1) e (notReply r t.third v.second)
  exact t.exterior v kj (eq ▸ T.site (debt t.third).2.1.1)

#print axioms Side.off
end Flex.Board
