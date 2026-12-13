import CylinderModel

namespace CylinderSeven

-- A reachability predicate for existential histories, independent of Force.
inductive Reach : Nat → Nat → Nat → Prop
| start : Reach 0 0 0
| play {k b w x y : Nat} (past : Reach k b w)
    (black : x ∈ free b w) (legal : blackWins (put b x) = false)
    (white : y ∈ free (put b x) w) :
    Reach (k+1) (put b x) (put w y)

private theorem remove_free (b w x : Nat) :
    free (put b x) w = (free b w).erase x ∧ free b (put w x) = (free b w).erase x := by
  have d : (free b w).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  rw [d.erase_eq_filter x]
  unfold free
  rw [List.filter_filter]
  constructor <;> apply List.filter_congr <;> intro i _ <;>
    simp only [put, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] <;>
    by_cases h : x = i <;> simp [h, Ne.symm] <;>
    grind

private theorem lose_at_most (ls : List (List Nat)) (w x : Nat) :
    (ls.filter fun g => !(g.any w.testBit)).length ≤
    (ls.filter fun g => !(g.any (put w x).testBit)).length +
    (ls.filter fun g => g.contains x).length := by
  induction ls with
  | nil => simp
  | cons g rest ih =>
    have p : (g.any (put w x).testBit) = (g.any w.testBit || g.contains x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, put,
        Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      grind
    simp only [List.filter_cons, p]
    cases a : g.any w.testBit <;> cases d : g.contains x <;> simp only [Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, List.length_cons] <;> omega

private theorem degree4 : ∀ x ∈ cells,
    (targets.filter (fun g => g.contains x)).length = 4 := by
  have test : (cells.all (fun x => decide ((targets.filter (fun g => g.contains x)).length = 4))) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp test x hx)

private theorem counts {k b w : Nat} (h : Reach k b w) :
    (free b w).length + 2*k = 28 ∧ 25 ≤ (live b w).length + 4*k := by
  induction h with
  | start =>
    simp only [live, List.length_mergeSort, List.length_map]
    decide +kernel
  | @play k b w x y past black legal white ih =>
    have hits := lose_at_most targets w y
    rw [degree4 y (List.mem_filter.mp white).1] at hits
    have a := List.length_erase_of_mem black
    have b' := List.length_erase_of_mem white
    have c := List.length_pos_of_mem black
    have d := List.length_pos_of_mem white
    rw [← (remove_free b w x).1] at a
    rw [← (remove_free (put b x) w y).2] at b'
    simp only [live, List.length_mergeSort, List.length_map] at ih ⊢
    omega

theorem earliest_lower {k b w : Nat} (h : Reach k b w) (ok : Pairable b w) : 4 ≤ k := by
  have enough := capacity _ _ ok
  have facts := counts h
  omega

theorem earliest_witness : ∃ b w, Reach 4 b w ∧ Pairable b w := by
  have a := Reach.play (x:=0) (y:=3) Reach.start (by decide) (by decide) (by decide)
  have b := Reach.play (x:=1) (y:=4) a (by decide) (by decide) (by decide)
  have c := Reach.play (x:=2) (y:=10) b (by decide) (by decide) (by decide)
  have d := Reach.play (x:=7) (y:=25) c (by decide) (by decide) (by decide)
  exact ⟨_,_,d,(cover_iff _ _).mp (by native_decide)⟩

theorem earliest_exact : ∀ n, (∃ t b w, t ≤ n ∧ Reach t b w ∧ Pairable b w) ↔ 4 ≤ n := by
  intro n
  constructor
  · rintro ⟨t,b,w,le,h,p⟩
    exact Nat.le_trans (earliest_lower h p) le
  · intro le
    obtain ⟨b,w,h,p⟩ := earliest_witness
    exact ⟨4,b,w,le,h,p⟩

#print axioms earliest_exact
end CylinderSeven

