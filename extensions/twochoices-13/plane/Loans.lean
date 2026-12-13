import Dynamics
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y z : X}
variable (r : Rule T) {B W : SetOf X}

def home (T : Board X) (k : Nat) (x : X) :=
  if a : T.loan k x then choose a.2 else k

theorem debt (h : T.loan k x) : T.home k x ≠ k ∧ T.major (T.home k x) x := by
  rw [home,dite_eq_left h];exact choose_spec h.2

theorem elsewhere (a : T.loan k x) (b : T.loan k y) (n : x≠y) :
    T.home k x ≠ T.home k y := by
  intro eq
  have z : T.L (T.home k x) y := eq.symm ▸ T.site (debt b).2.1.1
  exact (debt a).1 (T.linear (T.site (debt a).2.1.1) z (T.site a.1) (T.site b.1) n)

theorem outside (a : T.loan k x) : ¬ T.L k (start r x) := by
  have t := (strongReply r (debt a).2).1
  intro b
  exact (debt a).1 (T.linear t.1 t.2.1 (T.site a.1) b t.2.2.1)

theorem different (a : T.loan k x) (b : T.loan k y) (n : x≠y) :
    start r x ≠ start r y := by
  intro e
  have u := (strongReply r (debt a).2).2
  have v := (strongReply r (debt b).2).2
  rw [← e] at v
  exact elsewhere a b n (disjointCore r u v (T.spans (T.site (debt a).2.1.1))
    (T.spans (T.site (debt b).2.1.1)))

def interferes (k : Nat) (x y : X) := T.L (T.home k y) (start r x)

theorem noBoth (a : T.loan k x) (b : T.loan k y) (n : x≠y)
    (u : interferes r k x y) (v : interferes r k y x) : False :=
  elsewhere a b n (T.linear (strongReply r (debt a).2).1.2.1 v u
    (strongReply r (debt b).2).1.2.1 (different r a b n))

theorem playDebt (few : early B) (s : r.inv B W) (c : T.clear k W) (a : T.loan k x)
    (n : ¬ B x) (u : T.clear (T.home k x) W) :
    r.inv (played B x) (added W x (start r x)) ∧
    T.clear k (added W x (start r x)) := by
  obtain ⟨v,e,h⟩ := r.move _ _ s x n (c x (T.site a.1))
  have f := forced r few h u (debt a).2
  have t := strongReply r (debt a).2
  have z := T.uniqueIn (debt a).2.1 ⟨t.1.1,f.2,e.1.resolve_left f.1⟩ t.1
  rw [z] at h
  exact ⟨h,clearMore c (fun e => outside r a e.2)⟩

theorem away {x y : X} (c : T.clear (T.home k y) W)
    (m : ¬ interferes r k x y) : T.clear (T.home k y) (added W x (start r x)) :=
  clearMore c fun t => m t.2

include r in
theorem removeOne (a : T.loan k x) : ∃ S, T.Ring k S ∧ ¬ S x := by
  obtain ⟨s,c⟩ := playDebt r early0 r.empty (vacant k) a (fun v => v) (vacant _)
  obtain ⟨S,t,n⟩ := survives r s (T.spans (T.site a.1)) c early1.nearAny
  exact ⟨S,t,fun h => n x h (.inl rfl)⟩

theorem orderedTwo (a : T.loan k x) (b : T.loan k y) (n : x≠y)
    (m : ¬interferes r k x y) : ∃ S, T.Ring k S ∧ ¬S x ∧ ¬S y := by
  obtain ⟨s,c⟩ := playDebt r early0 r.empty (vacant k) a (fun v => v) (vacant _)
  obtain ⟨h,d⟩ := playDebt r early1 s c b (fun q => n (q.resolve_right id).symm) (away r (vacant _) m)
  obtain ⟨S,t,v⟩ := survives r h (T.spans (T.site a.1)) d early2.nearAny
  exact ⟨S,t,fun e => v x e (.inr (.inl rfl)),fun e => v y e (.inl rfl)⟩

include r in
theorem removeTwo (a : T.loan k x) (b : T.loan k y) : ∃ S, T.Ring k S ∧ ¬S x ∧ ¬S y := by
  by_cases n : x=y
  · subst y
    obtain ⟨S,c,d⟩ := removeOne r a
    exact ⟨S,c,d,d⟩
  by_cases m : interferes r k x y
  · obtain ⟨S,c,d,e⟩ := orderedTwo r b a (Ne.symm n) (noBoth r a b n m)
    exact ⟨S,c,e,d⟩
  exact orderedTwo r a b n m

theorem three (a : T.loan k x) (b : T.loan k y) (v : T.loan k z)
    (n : x≠y) (p : x≠z) (q : y≠z)
    (i : ¬interferes r k x y) (l : ¬interferes r k x z) (j : ¬interferes r k y z) :
    ∃ S, T.Ring k S ∧ ¬S x ∧ ¬S y ∧ ¬S z := by
  obtain ⟨s,c⟩ := playDebt r early0 r.empty (vacant k) a (fun t => t) (vacant _)
  obtain ⟨h,d⟩ := playDebt r early1 s c b (fun e => n (e.resolve_right id).symm) (away r (vacant _) i)
  have nz : ¬played (played blank x) y z := by
    rintro (u|u|u)
    · exact q u.symm
    · exact p u.symm
    exact u
  obtain ⟨t,f⟩ := playDebt r early2 h d v nz (away r (away r (vacant _) l) j)
  obtain ⟨S,g,w⟩ := survives r t (T.spans (T.site a.1)) f (early2.nearAny.add (T.site v.1))
  exact ⟨S,g,fun e => w x e (.inr (.inr (.inl rfl))),fun e => w y e (.inr (.inl rfl)),
    fun e => w z e (.inl rfl)⟩

#print axioms removeTwo
#print axioms three
end Flex.Board
