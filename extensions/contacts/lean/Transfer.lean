module
public import Cover
meta import Cover
@[expose] public section
namespace Contacts

theorem tests_ok : localTests = true := by native_decide

theorem table_row (b : Fin 32) :
    (ordinaryTest b = true ∧ reserveTest b = true ∧ fixedTest b = true) ∧
    (if exceptions.contains b then checkSpecial b && checkRescue b else checkNormal b) = true := by
  have h := List.all_eq_true.mp tests_ok b.val (List.mem_range.mpr b.isLt)
  simpa [and_assoc] using h

theorem test_fresh :
    checkRow freshRow 16 && covers (takeW (named freshRow ++ ins) 4) := by native_decide

theorem rules (ok : libraryOK) : LocalRules where
  ordinary := by
    intro b
    have test := (table_row b).1.1
    unfold ordinaryTest at test
    generalize expandRow table17 b.val = r at test
    obtain ⟨w,a⟩ := r
    simp only [Bool.and_eq_true] at test
    obtain ⟨pa,h⟩ := row_valid test.1.1.1
    refine ⟨a,pa,h,w,?_⟩
    rw [Pos.one_white,Pos.one_black]
    exact use_library ok test.2
  reserve := by
    intro b
    have test := (table_row b).1.2.1
    unfold reserveTest at test
    generalize expandRow table16 b.val = r at test
    obtain ⟨w,a⟩ := r
    simp only [Bool.and_eq_true, bne_iff_ne,decide_eq_true_eq] at test
    obtain ⟨pa,h⟩ := row_valid test.1.1.1
    refine ⟨a,pa,h,w,?_⟩
    rw [Pos.room_white _ (Nat.ne_of_lt test.1.1.2),Pos.room_black _ (Nat.ne_of_lt b.isLt)]
    exact use_library ok test.2
  fresh := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test_fresh
    obtain ⟨p,t⟩ := row_valid a
    refine ⟨freshRow,p,t,⟨4,by decide⟩,?_⟩
    rw [Pos.must_white]
    exact use_library ok b

theorem fixed_safe (ok : libraryOK) : Safe (named fixedRow) := by
  have ans : ∀ b, b < 32 → Answer (named fixedRow) b := by
    intro b hb
    have h := (table_row ⟨b,hb⟩).1.2.2
    simp only [fixedTest,Bool.and_eq_true,bne_iff_ne] at h
    exact ⟨_,h.1.2,use_library ok h.2⟩
  apply from_answers
  intro b
  by_cases h : b < 32
  · exact ans b h
  refine weaker (ans 0 (by decide)) ?_
  intro e he he'
  have pf : Profile fixedRow := (row_valid (k:=11) (by decide +kernel : checkRow fixedRow 11)).1
  exact False.elim (h (within_base pf _ (has_support.mpr ⟨e,List.mem_append_left _ he,he'⟩)))

#print axioms rules
end Contacts
