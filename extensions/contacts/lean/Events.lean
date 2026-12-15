module
public import Layout
@[expose] public section
/-! # One marker and a family of possible defects

Count a failed block once even when several local fragments are complete.
This gives the interface equivalence of Section 8 for arbitrary finite
families on disjoint copies of the 32 real cells. The meter measures the
deficit 2 - c, not the capacity c. -/
namespace Contacts.Events

abbrev game : Arena where
  S := Pos
  I := Fin 32
  good s := 0 ∉ s.g
  cost s := min (s.l.count 0) 1
  B s b t := t = s.black b
  W s t := ∃ w, t = s.white w
  pass s := ⟨32,s.pass.symm⟩

noncomputable def meter : Arena.Meter game :=
  ⟨Pos.weight,Pos.points,Pos.failed,Pos.settled⟩

theorem pressure : Arena.Pressure meter where
  drop := by rintro s t ⟨w,rfl⟩; exact s.drops w
  free := by rintro s t c ⟨w,rfl⟩; exact Pos.waiting c w
  fatal := by
    intro s g f
    obtain ⟨b,h,t,z⟩ := Pos.push_dead (s:=s) g f
    refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
    rintro x rfl
    refine ⟨Pos.decreases h,t,?_⟩
    rintro _ ⟨w,rfl⟩; exact z w
  force := by
    intro s g _ f
    change ¬ (s.full → s.robust) at f
    have a : s.full := Classical.byContradiction fun h => f (fun x => False.elim (h x))
    obtain ⟨b,h,t,z⟩ := Pos.push_fragile (s:=s) g a (fun r => f (fun _ => r))
    refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
    rintro x rfl
    refine ⟨Pos.decreases h,t,?_⟩
    rintro u ⟨w,rfl⟩
    exact .inr (Nat.le_trans s.cap2 (Nat.le_of_eq (Pos.two (z w)).symm))
  odd := by
    intro s g _ _ odd
    change s.points%2=1 at odd
    have bound := s.cap2
    have val : s.points = 1 := by omega
    have l : 0 ∉ s.l := by
      intro h
      have := Pos.two (Pos.robust_full (Pos.loss_robust (s:=s) h))
      omega
    obtain ⟨b,h,z⟩ := Pos.push_weak (s:=s) g l (Pos.positive (by omega))
    refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
    rintro x rfl
    refine ⟨Pos.decreases h,?_,?_⟩
    · change s.points < (s.black b).points
      rw [val,Pos.two (Pos.robust_full z)]; decide
    · rintro _ ⟨w,rfl⟩
      exact Nat.le_trans (Nat.le_of_eq val) (Pos.one (z w))
  excess := by
    intro s g _ _ p
    change 2*min (s.l.count 0) 1 < s.points at p
    have bound := s.cap2
    have l : 0 ∉ s.l := by
      intro h
      have : 0 < s.l.count 0 := List.count_pos_iff.mpr h
      omega
    obtain ⟨b,h,z⟩ := Pos.push_weak (s:=s) g l (Pos.positive (by omega))
    refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
    rintro x rfl
    refine ⟨Pos.decreases h,?_,?_⟩
    · exact Nat.le_trans bound (Nat.le_of_eq (Pos.two (Pos.robust_full z)).symm)
    · rintro _ ⟨w,rfl⟩
      have h1 := Pos.one (z w)
      change s.points ≤ ((s.black b).white w).points + 1
      omega

inductive R : Pos → Nat → Prop
  | full {s : Pos} (h : Safe s.must) : R s 0
  | tag {s : Pos} (h : Safe s.port) : R s 1
  | bare {s : Pos} (h : Safe s.g) : R s 2

theorem fund : Arena.Funding game R where
  bound := by
    intro s n h
    change 0 ∉ s.g ∧ 2 * min (s.l.count 0) 1 ≤ n
    cases h with
    | full h =>
      obtain ⟨g,z⟩ := Pos.clear h
      exact ⟨g,by simp [z]⟩
    | tag h =>
      obtain ⟨w,_,t⟩ := uniform_reply h 32
      rw [turn,Pos.open_tag] at t
      have no : 0 ∉ s.must :=
        fun p => hold_now (t 0) (mem_W.mpr ⟨p,not_has_zero⟩)
      have z : s.l.count 0 = 0 := List.count_eq_zero_of_not_mem
        (fun p => no (List.mem_append_right _ p))
      exact ⟨fun p => no (List.mem_append_left _ p),by simp [z]⟩
    | bare h => exact ⟨hold_now (h 0),by omega⟩
  receive := by
    intro s n h p
    cases h with
    | tag h =>
      obtain ⟨w,_,t⟩ := uniform_reply h 32
      rw [turn,Pos.open_tag,←Pos.must_white] at t
      exact ⟨_,⟨w,rfl⟩,.full t⟩
    | _ => contradiction
  step := by
    intro s n h b
    change Fin 32 at b
    refine ⟨s.black b,rfl,?_⟩
    cases h with
    | full h =>
      obtain ⟨w,_,t⟩ := uniform_reply h b
      rw [turn,←Pos.must_black,←Pos.must_white] at t
      exact .inl ⟨_,⟨w,rfl⟩,.full t⟩
    | tag h =>
      obtain ⟨w,_,t⟩ := uniform_reply h b
      rw [turn,←Pos.port_black _ (Nat.ne_of_lt b.isLt)] at t
      by_cases e : w=32
      · subst w; rw [Pos.off_tag] at t
        exact .inr ⟨rfl,.bare t⟩
      · rw [←Pos.port_white _ e] at t
        exact .inl ⟨_,⟨w,rfl⟩,.tag t⟩
    | bare h =>
      obtain ⟨w,_,t⟩ := uniform_reply h b
      exact .inl ⟨(s.black b).white w,⟨w,rfl⟩,.bare t⟩

theorem start (s : Pos) (g : Safe s.g) : R s s.points := by
  unfold Pos.points
  split
  · exact .bare g
  next h =>
    split
    · exact .tag (Classical.byContradiction h)
    next t => exact .full (Classical.byContradiction t)

noncomputable def capacity (s : Pos) := 2-s.points

theorem splice (s t : Pos) (a : Safe s.g) (b : Safe t.g) :
    (game.prod game).Wins (s,t) 1 ↔ 2 ≤ capacity s + capacity t := by
  unfold capacity
  have sp := s.cap2
  have tp := t.cap2
  constructor
  · intro w
    have v := (Arena.necessary (Arena.pressure_prod pressure pressure) w).2
    change s.points + t.points ≤ 2*1 at v
    omega
  · intro h
    exact Arena.funded (Arena.funding_prod fund fund)
      ⟨s.points,t.points,start s a,start t b,rfl⟩ (by omega)

#print axioms splice
end Contacts.Events
