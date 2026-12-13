import Light
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j : Nat} {x y a b z : X}
variable (r : Rule T) {B W : SetOf X}

theorem mate (s : T.duo k x y) : T.step k x y := by
  have u : x=x ∨ x=y := .inl rfl
  obtain ⟨z,w,a⟩ := s.2.next _ u
  have f := w.resolve_left a.1.symm
  subst z
  exact ⟨s.2.on _ u,s.2.on _ (.inr rfl),a⟩

theorem follows (p : T.splitAt k x) (s : T.duo k x y)
    (t : T.legal x z) (u : T.insideReply k x z) : z=y :=
  T.uniqueIn p ⟨T.site p.1,u.2,t.resolve_left u.1⟩ (mate s)

theorem Block.still (t : T.Block k x y a b)
    {S} (s : T.Ring k S) (n : ¬S x) : S a ∧ S b := by
  have ny : ¬S y := by
    intro h
    obtain ⟨z,d,g⟩ := s.next _ h
    have e := T.uniqueIn t.second.1 ⟨s.on _ h,s.on _ d,g⟩ (mate (duoSymm t.uv))
    exact n (e ▸ d)
  apply memberTwo s
  intro z h
  have d := t.all _ ⟨_,s,h⟩
  grind only

theorem Block.live (t : T.Block k x y a b) (s : r.inv B W) (c : T.clear k W)
    (near0 : near B (T.L k)) (u : B x) : ¬ B a := by
  obtain ⟨S,d,e⟩ := survives r s (T.spans (T.site t.first.1.1)) c near0
  exact e _ (t.still d (fun h => e _ h u)).1

theorem Block.need (t : T.Block k x y a b) (s : r.inv B W) (c : T.clear k W)
    (few : early B) (u : B x) : ¬ T.clear (T.home k a) W := by
  intro w
  obtain ⟨v,d⟩ := playDebt r few s c t.third (t.live r s c few.nearAny u) w
  exact t.live r v d (few.nearAny.add (T.site t.third.1)) (.inr u) (.inl rfl)

def owner (r : T.Rule) (k : Nat) (x : X) :=
  T.insideReply k x (start r x)

theorem Block.exit (t : T.Block k x y a b) (n : ¬owner r k x) :
    start r x≠x ∧ T.L (T.home k a) (start r x) := by
  have s := t.need r (begins r x).2 (clearMore (vacant _) n) early1 (.inl rfl)
  apply Classical.byContradiction
  intro no
  exact s (clearMore (vacant _) no)

theorem Block.out (t : T.Block k x y a b) (n : ¬owner r k x) :
    ¬T.L k (start r x) := fun u => n ⟨(t.exit r n).1,u⟩

theorem Block.point (t : T.Block k x y a b) (n : ¬owner r k x) :
    ∃ i, i≠k ∧ T.active i x ∧ owner r i x := by
  obtain ⟨i,d,g⟩ := t.first.1.2
  obtain ⟨p,u⟩ := T.uses g
  have f := (t.exit r n).1
  have e := T.options (mate t.uv) u d.symm ((begins r x).1.1.resolve_left f)
  have h := e.resolve_left (fun z => n ⟨f,z.symm ▸ (mate t.uv).2.1⟩)
  exact ⟨i,d,g,f,h.symm ▸ u.2.1⟩

theorem Block.distinct (t : T.Block k x y a b) : [x,y,a,b].Nodup := by
  simp [t.uv.1,t.ab.1,differentRoles t.first t.third,differentRoles t.first t.fourth,
    differentRoles t.second t.third,differentRoles t.second t.fourth]

#print axioms Block.need
end Flex.Board
