import Mate

namespace Outside

def demand (F : Goals) (b u : Nat) : Bool :=
  b != u && F.any (fun e => e == (2^b ||| 2^u))

theorem single {F : Goals} (ok : Safe F) (b : Nat) : 2^b ∉ F := by
  intro h
  obtain ⟨w,s,p⟩ := ok.step b
  apply p.alive
  apply mem_turn.mpr
  refine ⟨2^b,h,by simp [s],?_⟩
  simp [dec]

theorem required {F : Goals} {b u w : Nat} (d : demand F b u = true)
    (n : b ≠ w) (ok : Safe (turn F b w)) : w = u := by
  obtain ⟨a,v⟩ := divideAnd d
  have ne := bne_iff_ne.mp a
  obtain ⟨e,h,t⟩ := List.any_eq_true.mp v
  have a' := beq_iff_eq.mp t
  subst e
  apply Classical.byContradiction
  intro z
  apply single ok u
  apply mem_turn.mpr
  refine ⟨_,h,by simp [n,Ne.symm z],?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases y : b = i
  · subst i; simp [dec,ne.symm]
  · simp [dec,y]

/-- Follow a list of forced replies, then exhibit a fork at x. -/
abbrev Line := List (Nat × Nat) × Nat × Nat × Nat

def wave (F : Goals) : List (Nat × Nat) → Nat → Nat → Nat → Bool
  | [], x, y, z => y != z && demand F x y && demand F x z
  | (u,v)::xs, x, y, z =>
      demand F u v && wave (turn F u v) xs x y z

theorem waveBad {xs : List (Nat × Nat)} {x y z : Nat} {F : Goals}
    (p : wave F xs x y z = true) : ¬ Safe F := by
  intro t
  induction xs generalizing F with
  | nil =>
    simp only [wave] at p
    obtain ⟨a,b⟩ := divideAnd p
    obtain ⟨r,s⟩ := divideAnd a
    obtain ⟨w,n,h⟩ := t.step x
    exact bne_iff_ne.mp r ((required s n h).symm.trans (required b n h))
  | cons head xs ih =>
    obtain ⟨u,v⟩ := head
    simp only [wave] at p
    obtain ⟨a,b⟩ := divideAnd p
    obtain ⟨w,n,h⟩ := t.step u
    have := required a n h
    subst w
    exact ih b h

def rush (F : Goals) (lines : List Line) : Bool :=
  lines.any fun l => wave F l.1 l.2.1 l.2.2.1 l.2.2.2

theorem rushBad {F : Goals} {ls : List Line} (r : rush F ls = true) : ¬ Safe F := by
  obtain ⟨_,_,s⟩ := List.any_eq_true.mp r
  exact waveBad s

theorem turn_eq {F : Goals} {b n w : Nat}
    (s : ∀ e ∈ F, e < 2^n) (lw : n ≤ w) :
    turn F b w = turn F b n := by
  have e : ∀ j, n ≤ j → (F.filter fun x => !(x.testBit j)) = F := by
    intro j a
    apply List.filter_eq_self.mpr
    intro x hx
    have z := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (s x hx) (Nat.pow_le_pow_right (by decide) a))
    simp [z]
  simp only [turn, e w lw, e n (Nat.le_refl _)]

def test (F : Goals) (b n : Nat) (keep : List Nat) (ls : List Line) : Bool :=
  decide (b < n) && (F.all fun x => decide (x < 2^n)) &&
  (keep.all fun w => decide (w < n)) &&
  (List.range (n+1)).all fun w => b == w || keep.contains w || rush (turn F b w) ls

theorem insist {F : Goals} {b n : Nat} {keep : List Nat} {ls : List Line}
    (p : test F b n keep ls = true) (ok : Safe F) : ∃ w ∈ keep, Safe (turn F b w) := by
  obtain ⟨w,nw,v⟩ := ok.step b
  obtain ⟨z,step⟩ := divideAnd p
  obtain ⟨z,_⟩ := divideAnd z
  obtain ⟨r,smallF⟩ := divideAnd z
  have lb : b < n := of_decide_eq_true r
  have h : b ≠ min w n := by omega
  have safe : Safe (turn F b (min w n)) := by
    by_cases q : w ≤ n
    · simpa only [Nat.min_eq_left q] using v
    · have t : n ≤ w := by omega
      rw [turn_eq (fun g a => of_decide_eq_true (List.all_eq_true.mp smallF g a)) t] at v
      simpa only [Nat.min_eq_right t] using v
  have m := List.all_eq_true.mp step (min w n) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at m
  rcases m with (e|e)|e
  · exact False.elim (h e)
  · exact ⟨_,e,safe⟩
  · exact False.elim (rushBad e safe)

end Outside

