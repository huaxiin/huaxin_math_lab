import Relay
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b z p q : X}
variable (r : Rule T)

/-- A line through the exterior point w meets the two intersecting
    targets in points different from their common point x. -/
structure Ray (T : Board X) (k j : Nat) (x w : X) (i : Nat) : Prop where
  through : T.L i w
  first : ∃ a, T.L i a ∧ T.L k a ∧ x≠a
  other : ∃ z, T.L i z ∧ T.L j z ∧ x≠z

/-- In the four directions at most TWO such rays exist. -/
def fourDirections (T : Board X) :=
  ∀ {k j x w i l n}, k≠j → T.L k x → T.L j x → ¬T.L k w → ¬T.L j w →
    T.Ray k j x w i → T.Ray k j x w l → T.Ray k j x w n →
    i≠l → i≠n → l≠n → False

/-- If the opening response to x on one side misses the other, the
    primary through each peripheral point on the receiving side is a ray. -/
theorem Side.beam (t : T.Side k x y a) (v : T.Side j x z p)
    (kj : k≠j) (m : T.L (T.home k a) z) (off : ¬T.L j (start r a)) :
    T.Ray k j x (start r a) (T.home j p) := by
  have e := t.swap r v kj m off
  exact ⟨t.cut r v kj off,
    ⟨_,(strongReply r (debt v.third).2).1.2.1,e,notReply r v.third t.first⟩,
    ⟨_,T.site (debt v.third).2.1.1,T.site v.third.1,differentRoles v.first v.third⟩⟩

theorem Side.beamRev (t : T.Side k x y a) (v : T.Side j x z p)
    (kj : k≠j) (m : T.L (T.home j p) y) (off : ¬T.L k (start r p))
    :
    T.Ray j (T.home k a) (start r a) y (T.home j p) := by
  have pa : start r a ≠ p := by
    intro e
    have u := (strongReply r (debt t.third).2).2
    rw [e] at u
    exact v.other t m (disjointCore r (debt v.third).2.2 u
      (T.spans (T.site (debt v.third).2.1.1)) (T.spans (T.site (debt t.third).2.1.1)))
  exact ⟨m,⟨_,T.site (debt v.third).2.1.1,T.site v.third.1,pa⟩,
     ⟨_,(strongReply r (debt v.third).2).1.2.1,v.cut r t kj.symm off,
       (v.diff r t (v.other t m)).symm⟩⟩

include r in
theorem Side.separation (g : T.fourDirections)
    (t : T.Side k x y a) (v : T.Block j x z p q) (kj : k≠j) : False := by
  have kx := T.site t.first.1.1
  have jx := T.site v.first.1.1
  have ha := (strongReply r (debt t.third).2).1
  have pq := elsewhere v.third v.fourth v.ab.1
  by_cases owns : owner r k x
  · have n : ¬owner r j x := fun h => kj (T.linear kx owns.2 jx h.2 owns.1.symm)
    obtain ⟨l,op⟩ := v.side.off r t kj.symm n owns
    obtain ⟨u,oq⟩ := v.alt.side.off r t kj.symm n owns
    have ra := v.side.swap r t kj.symm l op
    have ja : j≠T.home k a := fun e => t.exterior v.side kj (e.symm ▸ ha.1)
    have y0 := T.site t.second.1.1
    have n0 : ¬ T.L (T.home k a) y := fun e =>
      (debt t.third).1 (T.linear e ha.1 y0 (T.site t.third.1) (differentRoles t.second t.third))
    have first : T.Ray j (T.home k a) (start r a) y k :=
      ⟨y0,⟨x,kx,jx,(notReply r t.third t.first).symm⟩,⟨a,T.site t.third.1,ha.1,ha.2.2.1.symm⟩⟩
    exact g ja ra ha.2.1 (t.miss v.side kj) n0 first
      (t.beamRev r v.side kj l op) (t.beamRev r v.alt.side kj u oq)
      (fun h => v.side.exterior t kj.symm (h.symm ▸ T.site (debt v.third).2.1.1))
      (fun h => v.alt.side.exterior t kj.symm (h.symm ▸ T.site (debt v.fourth).2.1.1)) pq
  have m : owner r j x := by
    apply Classical.byContradiction
    intro no
    obtain ⟨i,f,s,i0⟩ := v.point r no
    have e := (T.labels t.first.1.1 v.first.1.1 s kj).resolve_right f
    exact owns (e ▸ i0)
  obtain ⟨l,off⟩ := t.off r v.side kj owns m
  have first : T.Ray k j x (start r a) (T.home k a) :=
    ⟨ha.2.1,⟨a,ha.1,T.site t.third.1,differentRoles t.first t.third⟩,
      ⟨z,l,T.site v.second.1.1,v.uv.1⟩⟩
  exact g kj kx jx (outside r t.third) off first (t.beam r v.side kj l off)
    (t.beam r v.alt.side kj l off) (t.other v.side l) (t.other v.alt.side l) pq

include r in
theorem Side.unshared (g : T.fourDirections) (t : T.Side k x y a) :
    ¬T.sharedThin k x := by
  rintro ⟨j,d,u,h⟩
  obtain ⟨z,p,q,v⟩ := orient h (renew t.first u)
  exact t.separation r g v d.symm

#print axioms Side.unshared
end Flex.Board
