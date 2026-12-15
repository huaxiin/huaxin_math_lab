module
public import Value
@[expose] public section
/-! # How the split marker is spent

For two different original sevens both to fail, their union must be
completed. We form these unions on *list occurrences*, never on a set
of residual masks. Two lines becoming identical therefore cannot cause
an undercount. -/
namespace Contacts

def mates (e : Nat) (l : Game) := l.map fun t => e ||| t
def pairs : Game → Game
  | [] => []
  | e::l => mates e l ++ pairs l

theorem two_lost {l : Game} (p : 2 ≤ l.count 0) : 0 ∈ pairs l := by
  induction l with
  | nil => simp at p
  | cons x l ih =>
    rw [pairs]
    by_cases h : x=0
    · subst x
      have h : 0 < l.count 0 := by
        rw [List.count_cons] at p
        simp only [beq_self_eq_true,ite_true] at p
        omega
      exact List.mem_append_left _ (List.mem_map.mpr ⟨0,List.count_pos_iff.mp h,rfl⟩)
    · apply List.mem_append_right
      apply ih
      simpa [List.count_cons,h] using p

theorem mates_black (e l b) :
    takeB (mates e l) b = mates (cut b e) (takeB l b) := by
  simp [takeB,mates,List.map_map,Function.comp_def,cut_or]

theorem mates_white (e l w) :
    takeW (mates e l) w = if e.testBit w then [] else mates e (takeW l w) := by
  induction l with
  | nil => simp [takeW,mates]
  | cons t l ih =>
    cases q : e.testBit w <;> cases r : t.testBit w <;>
      simp [q,r,takeW,mates] at ih ⊢ <;> exact ih

theorem pairs_black (l b) : takeB (pairs l) b = pairs (takeB l b) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [pairs,takeB_join,mates_black,ih]
    rfl

theorem pairs_white (l w) : takeW (pairs l) w = pairs (takeW l w) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [pairs,takeW_join,mates_white,ih]
    cases h : e.testBit w <;> simp [h,takeW,pairs]

namespace Pos
def capOne (s : Pos) : Game := s.g ++ pairs s.l
def room (s : Pos) : Game := s.capOne ++ withTag s.l 32

theorem one_black (s : Pos) (b : Nat) :
    (s.black b).capOne = takeB s.capOne b := by rw [capOne,capOne,takeB_join,pairs_black]; rfl
theorem one_white (s : Pos) (w : Nat) :
    (s.white w).capOne = takeW s.capOne w := by rw [capOne,capOne,takeW_join,pairs_white]; rfl
theorem room_black (s : Pos) {b} (n : b ≠ 32) :
    (s.black b).room = takeB s.room b := by
  rw [room,room,one_black,takeB_join,tag_black _ n]; rfl
theorem room_white (s : Pos) {w} (n : w ≠ 32) :
    (s.white w).room = takeW s.room w := by
  rw [room,room,one_white,takeW_join,tag_white _ n]; rfl

theorem cash (s : Pos) : takeW s.room 32 = s.capOne := by
  rw [room,takeW_join,kill_tag,←one_white,pass,List.append_nil]

theorem receive {s : Pos} (p : Safe s.room) : ∃ w, Safe (s.white w).must := by
  have q : Safe s.port := by
    apply safe_mono _ p
    exact join_refines (fun e m => ⟨e,List.mem_append_left _ m,sub_refl _⟩) (refine_refl _)
  obtain ⟨w,_,v⟩ := uniform_reply q 32
  rw [turn,open_tag,←must_white] at v
  exact ⟨w,v⟩

theorem capped {s : Pos} (p : Safe s.capOne) : 0 ∉ s.g ∧ s.l.count 0 ≤ 1 := by
  have h := hold_now (p 0)
  exact ⟨fun z => h (List.mem_append_left _ z),
         Nat.le_of_not_lt fun u => h (List.mem_append_right _ (two_lost u))⟩
theorem clear {s : Pos} (p : Safe s.must) : 0 ∉ s.g ∧ s.l.count 0 = 0 := by
  have h := hold_now (p 0)
  exact ⟨fun z => h (List.mem_append_left _ z),List.count_eq_zero_of_not_mem
    (fun z => h (List.mem_append_right _ z))⟩

theorem continue_room {s : Pos} (p : Safe s.room) (b : Fin 32) :
    (∃ w, Safe ((s.black b).white w).room) ∨ Safe (s.black b).capOne := by
  obtain ⟨w,_,q⟩ := uniform_reply p b
  rw [turn,←room_black _ (Nat.ne_of_lt b.isLt)] at q
  by_cases e : w=32
  · subst w; right; rwa [cash] at q
  · left; exact ⟨w,by rwa [room_white _ e]⟩

end Pos

/-- All finite input needed for the unlimited number of boards. -/
structure LocalRules : Prop where
  ordinary : ∀ b : Fin 32, ∃ a, ∃ p : Profile a, 17 ≤ score a ∧
    ∃ w, Safe (((Pos.initial a p).black b).white w).capOne
  reserve : ∀ b : Fin 32, ∃ a, ∃ p : Profile a, 16 ≤ score a ∧
    ∃ w, Safe (((Pos.initial a p).black b).white w).room
  fresh : ∃ a, ∃ p : Profile a, 16 ≤ score a ∧
    ∃ w : Fin 32, Safe ((Pos.initial a p).white w).must

namespace Site
inductive R : Site → Nat → Prop
  | zero {s : Pos} (h : Safe s.must) : R (fixed s) 0
  | spare {s : Pos} (h : Safe s.room) : R (fixed s) 1
  | alone {s : Pos} (h : Safe s.capOne) : R (fixed s) 2
  | low {k} (h : k ≤ 16) : R (blank k) 1
  | high {k} (h : k ≤ 17) : R (blank k) 2

theorem funding (z : LocalRules) : Arena.Funding game R where
  bound := by
    intro s n p
    change good s ∧ 2*cost s ≤ n
    cases p with
    | @zero s h =>
      obtain ⟨g,e⟩ := Pos.clear h
      exact ⟨g,by simp [cost,e]⟩
    | @spare s h =>
      obtain ⟨w,v⟩ := Pos.receive h
      have t := hold_now (v 0)
      rw [Pos.must_white] at t
      have nz : 0 ∉ s.must := fun ht => t (mem_W.mpr ⟨ht,not_has_zero⟩)
      have e : s.l.count 0 = 0 := List.count_eq_zero_of_not_mem
        (fun ht => nz (List.mem_append_right _ ht))
      exact ⟨fun ht => nz (List.mem_append_left _ ht),by simp [cost,e]⟩
    | @alone s h =>
      obtain ⟨g,e⟩ := Pos.capped h
      exact ⟨g,by change 2*s.l.count 0 ≤ 2; omega⟩
    | low _ => exact ⟨True.intro,by simp [cost]⟩
    | high _ => exact ⟨True.intro,by simp [cost]⟩
  receive := by
    intro s n p odd
    cases p with
    | spare h =>
      obtain ⟨w,q⟩ := Pos.receive h
      exact ⟨_,⟨w,rfl⟩,R.zero q⟩
    | low h =>
      obtain ⟨a,pa,le,w,q⟩ := z.fresh
      exact ⟨_,Or.inr ⟨a,pa,Nat.le_trans h le,w,rfl⟩,R.zero q⟩
    | _ => contradiction
  step := by
    intro s n p b
    change Fin 32 at b
    cases p with
    | @zero x h =>
      obtain ⟨w,_,t⟩ := uniform_reply h b
      rw [turn,←Pos.must_black,←Pos.must_white] at t
      exact ⟨fixed (x.black b),rfl,.inl ⟨_,⟨w,rfl⟩,R.zero t⟩⟩
    | @spare x h =>
      refine ⟨fixed (x.black b),rfl,?_⟩
      rcases Pos.continue_room h b with ⟨w,q⟩|q
      · exact .inl ⟨_,⟨w,rfl⟩,R.spare q⟩
      · exact .inr ⟨rfl,R.alone q⟩
    | @alone x h =>
      obtain ⟨w,_,t⟩ := uniform_reply h b
      rw [turn,←Pos.one_black,←Pos.one_white] at t
      exact ⟨fixed (x.black b),rfl,.inl ⟨_,⟨w,rfl⟩,R.alone t⟩⟩
    | low h =>
      obtain ⟨a,pa,le,w,q⟩ := z.reserve b
      exact ⟨_,⟨a,pa,Nat.le_trans h le,rfl⟩,.inl ⟨_,⟨w,rfl⟩,R.spare q⟩⟩
    | high h =>
      obtain ⟨a,pa,le,w,q⟩ := z.ordinary b
      exact ⟨_,⟨a,pa,Nat.le_trans h le,rfl⟩,.inl ⟨_,⟨w,rfl⟩,R.alone q⟩⟩

#print axioms funding
end Site
end Contacts
