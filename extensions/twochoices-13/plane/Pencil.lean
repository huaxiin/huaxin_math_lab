import Owners
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j l : Nat} {x y a b z p q w g d : X}
variable (r : Rule T)

theorem renew (u : T.loose k x) (e : T.active j x) : T.loose j x := by
  by_cases s : k=j
  · subst j;exact u
  exact ⟨⟨e,k,s,u.1.1⟩,u.2⟩

theorem anyLoose (u : T.loose k x) (z : T.core j y) (a0 : T.active j a) : x≠y := by
  intro e
  obtain ⟨S,m,_⟩ := a0
  have b : T.active j x := ⟨_,m,e.symm ▸ z _ m⟩
  exact u.2 j ⟨(renew u b).1,e.symm ▸ z⟩

theorem notReply (a0 : T.loan k a) (v : T.loose j x) : x≠start r a :=
  anyLoose v (strongReply r (debt a0).2).2 (debt a0).2.1.1

theorem offCentre (t : T.Block k x y a b) (v : T.Block j x z p q)
    (n : ¬ owner r k x) (m : owner r j x) : ¬T.L j (start r a) := by
  have f := follows v.first.1 v.uv (begins r x).1.1 m
  have h := (t.exit r n).2
  rw [f] at h
  intro u
  have e := T.linear h (strongReply r (debt t.third).2).1.2.1
    (T.site v.second.1.1) u (notReply r t.third v.second)
  have v0 := (debt t.third).2
  rw [e] at v0
  exact v.notMajor _ v0

/-- Attack a, then x. If y does not spoil p's mandatory target,
    the first response to a must spoil it. -/
theorem forceCut (t : T.Block k x y a b) (v : T.Block j x z p q)
    (n : ¬ owner r k x) (m : owner r j x) (u : ¬T.L (T.home j p) y) :
    T.L (T.home j p) (start r a) := by
  have cx := (begins r a).2
  have ca := clearMore (x:=a) (y:=start r a) (vacant k)
    (fun h => outside r t.third h.2)
  have nxy := differentRoles t.first t.third
  have ax : ¬ played blank a x := fun w => nxy (w.resolve_right id)
  obtain ⟨w,legal,s⟩ := r.move _ _ cx x ax (ca x (T.site t.first.1.1))
  have block : T.insideReply k x w := by
    apply Classical.byContradiction
    intro no
    exact t.live r s (clearMore ca no) early2.nearAny (.inl rfl) (.inr (.inl rfl))
  have w0 := follows t.first.1 t.uv legal.1 block
  subst w
  have kj : k≠j := fun e => n (e.symm ▸ m)
  have ny : ¬ T.L j y := fun l => kj
    (T.linear (T.site t.first.1.1) (T.site t.second.1.1) (T.site v.first.1.1) l t.uv.1)
  have cj := clearMore (x:=a) (y:=start r a) (vacant j)
    (fun h => offCentre r t v n m h.2)
  have must := v.need r s (clearMore cj (fun h => ny h.2)) early2 (.inl rfl)
  apply Classical.byContradiction
  intro no
  exact must (clearMore (clearMore (vacant _) (fun h => no h.2)) (fun h => u h.2))

#print axioms forceCut
end Flex.Board
