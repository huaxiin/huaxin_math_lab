module
public import Transfer
public import Adverse
meta import Transfer
@[expose] public section

namespace Contacts
/-- A mask of length eight, in order 2*x+y. -/
def inColumn (m x : Nat) := (m.testBit (2*x)).toNat + (m.testBit (2*x+1)).toNat
def admissible (a : Nat) : Bool :=
  decide (inColumn a 0 ≤ 1) && decide (inColumn a 0 + inColumn a 3 ≤ 2)

def classify (a : Nat) :=
  fits ins (choose a) &&
  if admissible a then largeGood.any (fun t => fits (choose t) (choose a))
  else smallBad.any (fun t => fits (choose a) (choose t))

theorem classes : (List.range 256).all classify = true := by native_decide
theorem class_count : ((List.range 256).filter admissible).length = 160 := by native_decide

theorem mate_forced {b : Nat} (h : b ∈ exceptions) {a w}
    (p : Safe (turn (core ++ choose a) b w)) : w = mate b := by
  have v : exceptions.all (fun c => c != mate c &&
      core.contains (bit c ||| bit (mate c))) = true := by decide +kernel
  have q := List.all_eq_true.mp v b h
  simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at q
  exact pair_forces q.1 (List.mem_append_left _ q.2) p

theorem exc_answer (ok : libraryOK) (b : Fin 32) (e : b.val ∈ exceptions) :
    mate b ≠ b.val ∧ ∀ t ∈ largeGood, Safe (forbidden b t) := by
  have h := (table_row b).2
  rw [ite_eq_left (List.contains_iff_mem.mpr e)] at h
  have c := (Bool.and_eq_true_iff.mp h).1
  simp only [checkSpecial,Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at c
  exact ⟨c.1.2,fun t ht => use_library ok (c.2 t ht)⟩

theorem regular_answer (ok : libraryOK) (b : Fin 32) (e : b.val ∉ exceptions) :
    Answer (core ++ ins) b := by
  have h := (table_row b).2
  rw [ite_eq_right (fun v => e (List.contains_iff_mem.mp v))] at h
  simp only [checkNormal,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨_,h.1.2,use_library ok h.2⟩

/-- At 4, 8, 20 or 24 the exact selection rule has two inequalities.
At every other first move any subset of the eight internal lines works. -/
theorem options (ok : libraryOK) (b : Fin 32) (a : Fin 256) :
    Answer (core ++ choose a) b ↔ b.val ∉ exceptions ∨ admissible a = true := by
  have t := List.all_eq_true.mp classes a.val (List.mem_range.mpr a.isLt)
  obtain ⟨small,t⟩ := Bool.and_eq_true_iff.mp t
  by_cases e : b.val ∈ exceptions
  · have both := exc_answer ok b e
    rw [or_iff_right (not_not_intro e)]
    by_cases h : admissible a = true
    · rw [ite_eq_left h] at t
      obtain ⟨v,hv,q⟩ := List.any_eq_true.mp t
      exact ⟨fun _ => h,fun _ => ⟨mate b,both.1,
        safe_mono (refW (refB (join_refines (refine_refl core) (fits_iff.mp q)) _) _) (both.2 _ hv)⟩⟩
    · rw [ite_eq_right h] at t
      obtain ⟨v,hv,q⟩ := List.any_eq_true.mp t
      refine ⟨?_,fun ht => False.elim (h ht)⟩
      rintro ⟨w,_,s⟩
      have z := mate_forced e s
      subst w
      exact False.elim (internal_attacks _ e _ hv
        (safe_mono (refW (refB (join_refines (refine_refl core) (fits_iff.mp q)) _) _) s))
  · obtain ⟨w,n,p⟩ := regular_answer ok b e
    exact ⟨fun _ => .inl e,fun _ => ⟨w,n,
      safe_mono (refW (refB (join_refines (refine_refl core) (fits_iff.mp small)) _) _) p⟩⟩

theorem rescue_all (ok : libraryOK) (b : Fin 32) :
    Answer ((H ++ [P]) ++ ins) b := by
  by_cases e : b.val ∈ exceptions
  · have h := (table_row b).2
    rw [ite_eq_left (List.contains_iff_mem.mpr e)] at h
    have c := (Bool.and_eq_true_iff.mp h).2
    simp only [checkRescue,Bool.and_eq_true,bne_iff_ne] at c
    exact ⟨_,c.1.2,use_library ok c.2⟩
  · obtain ⟨w,n,p⟩ := regular_answer ok b e
    have h : fits core (H ++ [P]) = true := by decide +kernel
    exact ⟨w,n,safe_mono (refW (refB (join_refines (fits_iff.mp h) (refine_refl _)) _) _) p⟩

end Contacts
