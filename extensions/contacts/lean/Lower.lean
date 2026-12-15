module
public import Bounds
public import Pressure
public import Value
@[expose] public section
namespace Contacts
namespace Pos

open Classical in
noncomputable def points (s : Pos) : Nat :=
  if s.full then 2 else if s.weak then 1 else 0

def settled (s : Pos) := s.full → s.robust

theorem cap2 (s : Pos) : s.points ≤ 2 := by
  unfold points; split <;> try split <;> omega
  omega
theorem two {s : Pos} (p : s.full) : s.points = 2 := by simp [points,p]
theorem one {s : Pos} (p : s.weak) : 1 ≤ s.points := by
  simp [points,p]
  split <;> omega
theorem positive {s : Pos} (p : 0 < s.points) : s.weak := by
  unfold points at p
  split at p
  next f => exact full_weak f
  next => split at p <;> first | assumption | contradiction

theorem waiting {s : Pos} (h : s.settled) (w : Nat) :
    s.points ≤ (s.white w).points + 1 := by
  by_cases p : s.full
  · have := one (h p w)
    rw [two p]
    omega
  · unfold points
    rw [ite_eq_right p]
    split <;> omega

theorem after_first {a : Row} (p : Profile a) :
    (((initial a p).black 4).white 1).weak := by
  intro h
  have n := internal_attacks 4 (by decide) 3 (by decide)
  apply n
  change Safe (turn (core ++ choose 3) 4 1)
  unfold must at h
  change Safe (turn (core ++ bands a) 4 1 ++ turn ins 4 1) at h
  rw [←turn_join] at h
  refine safe_mono (refW (refB (join_refines ?_ ?_) _) _) h
  · exact fun t ht => ⟨t,List.mem_append_left _ ht,sub_refl _⟩
  · exact fits_iff.mp (by decide +kernel : fits ins (choose 3) = true)

theorem after_quota {a : Row} (p : Profile a) (h : 17 ≤ score a) :
    (((initial a p).black 4).white 1).full := by
  intro s
  have y : Safe (afterTag a) := by
    unfold afterTag common
    rw [turn_join]
    have t : turn (withTag ins 32) 4 1 = withTag (turn ins 4 1) 32 := by
      rw [turn,tag_black _ (by decide),tag_white _ (by decide)]
      rfl
    rw [t]; exact s
  have := tag_limit p y
  omega

theorem unanswered {a : Row} (p : Profile a) (w : Nat) (h : w ≠ 1) :
    (((initial a p).black 4).white w).failed :=
  fun s => h (forced_one (a:=a) s)
end Pos

namespace Site

def start (k : Nat) := if 17 ≤ k then 2 else 1
noncomputable def price : Site → Nat
  | .blank k => start k
  | .fixed s => s.points
def rank : Site → Nat
  | .blank _ => 2^32
  | .fixed s => s.weight
def doom : Site → Prop
  | .blank _ => False
  | .fixed s => s.failed
def calm : Site → Prop
  | .blank _ => False
  | .fixed s => s.settled

noncomputable def meter : Arena.Meter game := ⟨rank,price,doom,calm⟩

theorem open_force (k : Nat) : Arena.Push meter (blank k)
    doom (fun t => doom t ∨ start k ≤ price t) := by
  refine ⟨(⟨4,by decide⟩ : Fin 32),?_⟩
  rintro t ⟨a,p,le,rfl⟩
  let x := (Pos.initial a p).black 4
  have f := Pos.unanswered p 32 (by decide)
  change (x.white 32).failed at f
  rw [Pos.pass] at f
  refine ⟨x.bound,f,?_⟩
  rintro u ⟨w,rfl⟩
  by_cases e : w = 1
  · right
    subst w
    change start k ≤ (x.white 1).points
    unfold start
    split
    next hk => exact Nat.le_of_eq (Pos.two (Pos.after_quota p (Nat.le_trans hk le))).symm
    next => exact Pos.one (Pos.after_first p)
  · exact .inl (Pos.unanswered p w e)

theorem pressure : Arena.Pressure meter where
  drop := by
    rintro (k|s) y h
    · rcases h with rfl|⟨a,p,_,w,rfl⟩
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Pos.bound _)
    · obtain ⟨w,rfl⟩ := h; exact s.drops w
  free := by
    rintro (k|s) y h w
    · exact False.elim h
    · obtain ⟨b,rfl⟩ := w; exact Pos.waiting h b
  fatal := by
    rintro (k|s) a f
    · exact False.elim f
    · obtain ⟨b,h,t,z⟩ := Pos.push_dead (s:=s) a f
      refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
      intro x hx
      change x = fixed (s.black b) at hx
      subst x
      refine ⟨Pos.decreases h,t,?_⟩
      rintro u ⟨w,rfl⟩
      exact z w
  force := by
    rintro (k|s) g _ f
    · exact open_force k
    · change ¬ (s.full → s.robust) at f
      have a : s.full := Classical.byContradiction fun h => f (fun x => False.elim (h x))
      obtain ⟨b,h,t,z⟩ := Pos.push_fragile (s:=s) g a (fun r => f (fun _ => r))
      refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
      intro x hx
      change x = fixed (s.black b) at hx; subst x
      refine ⟨Pos.decreases h,t,?_⟩
      rintro u ⟨w,rfl⟩
      exact .inr (Nat.le_trans s.cap2 (Nat.le_of_eq (Pos.two (z w)).symm))
  odd := by
    rintro (k|s) g _ c odd
    · exact False.elim c
    · change s.points%2=1 at odd
      have bound := s.cap2
      have val : s.points = 1 := by omega
      have l : 0 ∉ s.l := by
        intro h
        have := Pos.two (Pos.robust_full (Pos.loss_robust (s:=s) h))
        omega
      obtain ⟨b,h,z⟩ := Pos.push_weak (s:=s) g l (Pos.positive (by omega))
      refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
      intro x hx
      change x = fixed (s.black b) at hx; subst x
      refine ⟨Pos.decreases h,?_,?_⟩
      · change s.points < (s.black b).points
        rw [val,Pos.two (Pos.robust_full z)]; decide
      · rintro u ⟨w,rfl⟩
        exact Nat.le_trans (Nat.le_of_eq val) (Pos.one (z w))
  excess := by
    rintro (k|s) g _ c p
    · exact False.elim c
    · change 2*s.l.count 0 < s.points at p
      have bound := s.cap2
      have l : 0 ∉ s.l := by
        intro h
        have : 0 < s.l.count 0 := List.count_pos_iff.mpr h
        omega
      obtain ⟨b,h,z⟩ := Pos.push_weak (s:=s) g l (Pos.positive (by omega))
      refine ⟨(⟨b,s.inside b h⟩ : Fin 32),?_⟩
      intro x hx
      change x = fixed (s.black b) at hx; subst x
      refine ⟨Pos.decreases h,?_,?_⟩
      · exact Nat.le_trans bound (Nat.le_of_eq (Pos.two (Pos.robust_full z)).symm)
      · rintro u ⟨w,rfl⟩
        have h1 := Pos.one (z w)
        change s.points ≤ ((s.black b).white w).points + 1
        omega

#print axioms pressure
end Site
end Contacts
