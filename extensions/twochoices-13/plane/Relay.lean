import Side
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b z p q : X}
variable (r : Rule T)

theorem Side.fast (t : T.Side k x y a) (v : T.Side j x z p)
    (kj : k≠j) (off : ¬T.L j (start r a)) (u : ¬T.L (T.home j p) y) :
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
  have ny : ¬ T.L j y := fun l => kj
    (T.linear (T.site t.first.1.1) (T.site t.second.1.1) (T.site v.first.1.1) l t.uv.1)
  have cj := clearMore (x:=a) (y:=start r a) (vacant j)
    (fun h => off h.2)
  have must := v.need r s (clearMore cj (fun h => ny h.2)) early2 (.inl rfl)
  apply Classical.byContradiction
  intro no
  exact must (clearMore (clearMore (vacant _) (fun h => no h.2)) (fun h => u h.2))

/-- A first contact at the two peripheral points, followed by the common point.
    After taking a and p, x destroys the two remaining cycles at once. -/
theorem Side.cut (t : T.Side k x y a) (v : T.Side j x z p)
    (kj : k≠j) (off : ¬T.L j (start r a)) : T.L (T.home j p) (start r a) := by
  by_cases u : T.L (T.home j p) y
  case neg => exact t.fast r v kj off u
  have hx := T.site t.first.1.1
  have ha := T.site t.third.1
  have jx := T.site v.first.1.1
  have jp := T.site v.third.1
  have xp := differentRoles v.first v.third
  have pk : ¬T.L k p := fun h => kj (T.linear hx h jx jp xp)
  have np : ¬ played blank a p := fun e => pk ((e.resolve_right id).symm ▸ ha)
  have rp : ¬T.L k (start r p) := by
    intro e
    have e0 := T.linear u (strongReply r (debt v.third).2).1.2.1
      (T.site t.second.1.1) e (notReply r v.third t.second)
    exact pk (e0 ▸ T.site (debt v.third).2.1.1)
  apply Classical.byContradiction
  intro stop
  have j0 := clearMore (x:=a) (y:=start r a) (vacant j)
    (fun e => off e.2)
  have q0 := clearMore (x:=a) (y:=start r a) (vacant (T.home j p))
    (fun e => stop e.2)
  obtain ⟨s,cj⟩ := playDebt r early1 (begins r a).2 j0 v.third np q0
  have ck := clearMore (x:=p) (y:=start r p)
    (clearMore (x:=a) (y:=start r a) (vacant k) (fun e => outside r t.third e.2))
    (fun e => rp e.2)
  have nx : ¬ played (played blank a) p x := by
    rintro (e|e|e)
    · exact xp e
    · exact differentRoles t.first t.third e
    exact e
  obtain ⟨w,_,s0⟩ := r.move _ _ s x nx (ck x hx)
  have hitk : T.insideReply k x w := by
    apply Classical.byContradiction
    intro no
    exact t.live r s0 (clearMore ck no) (early2.nearAny.add hx) (.inl rfl)
      (.inr (.inr (.inl rfl)))
  have hitj : T.insideReply j x w := by
    apply Classical.byContradiction
    intro no
    exact v.live r s0 (clearMore cj no) (early2.nearAny.add jx) (.inl rfl)
      (.inr (.inl rfl))
  exact kj (T.linear hx hitk.2 jx hitj.2 hitk.1.symm)

theorem Side.other (_t : T.Side k x y a) (v : T.Side j x z p)
    (m : T.L (T.home k a) z) : T.home k a ≠ T.home j p := by
  intro e
  have l := T.linear (T.site v.second.1.1) (T.site v.third.1)
    (e ▸ m) (T.site (debt v.third).2.1.1) (differentRoles v.second v.third)
  exact (debt v.third).1 l.symm

theorem Side.diff (t : T.Side k x y a) (v : T.Side j x z p)
    (ne : T.home k a ≠ T.home j p) : start r a ≠ start r p := by
  intro e
  have u := (strongReply r (debt t.third).2).2
  have w := (strongReply r (debt v.third).2).2
  rw [← e] at w
  exact ne (disjointCore r u w (T.spans (T.site (debt t.third).2.1.1))
    (T.spans (T.site (debt v.third).2.1.1)))

/-- One forced reply must lie on the other target, since otherwise
    two different mandatory targets would share two core replies. -/
theorem Side.swap (t : T.Side k x y a) (v : T.Side j x z p)
    (kj : k≠j) (m : T.L (T.home k a) z) (off : ¬T.L j (start r a)) :
    T.L k (start r p) := by
  have ne := t.other v m
  apply Classical.byContradiction
  intro w
  exact ne (T.linear (strongReply r (debt t.third).2).1.2.1 (v.cut r t kj.symm w)
    (t.cut r v kj off) (strongReply r (debt v.third).2).1.2.1 (t.diff r v ne))

#print axioms Side.cut
#print axioms Side.swap
end Flex.Board
