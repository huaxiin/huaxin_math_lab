import ToolsThin
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b z p q : X}
variable (r : Rule T)

/-- A first contact at the two peripheral points, followed by the common point.
    After taking a and p, x destroys the two remaining cycles at once. -/
theorem doubleCut (t : T.Block k x y a b) (v : T.Block j x z p q)
    (n : ¬owner r k x) (m : owner r j x) : T.L (T.home j p) (start r a) := by
  by_cases u : T.L (T.home j p) y
  case neg => exact forceCut r t v n m u
  have kj : k≠j := fun e => n (e.symm ▸ m)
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
    (fun e => offCentre r t v n m e.2)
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

theorem twoHomes (t : T.Block k x y a b) (v : T.Block j x z p q)
    (n : ¬owner r k x) (m : owner r j x) : False :=
  elsewhere v.third v.fourth v.ab.1
    (T.linear (doubleCut r t v n m) (doubleCut r t.alt v n m)
      (doubleCut r t v.alt n m) (doubleCut r t.alt v.alt n m)
        (different r t.third t.fourth t.ab.1))

include r in
theorem noContact (thin : T.thin k) (u : T.loose k x) (g : T.active j x)
    (d : k≠j) : ¬T.thin j := by
  intro other
  obtain ⟨y,a,b,t⟩ := orient thin u
  obtain ⟨z,p,q,v⟩ := orient other (renew u g)
  by_cases m : owner r k x
  · have n : ¬ owner r j x := fun e =>
      d (T.linear (T.site t.first.1.1) m.2 (T.site g) e.2 m.1.symm)
    exact twoHomes r v t n m
  obtain ⟨i,f,w,o0⟩ := t.point r m
  have eq := (T.labels u.1.1 g w d).resolve_left f
  exact twoHomes r t v m (eq ▸ o0)

#print axioms doubleCut
#print axioms noContact
end Flex.Board
