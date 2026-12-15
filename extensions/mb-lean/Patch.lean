module
public import Guard

@[expose] public section

/-! Adding pairs on unused cells. Hints only choose cells. Membership,
disjointness and all target coverage are checked again in Lean. -/
namespace Contacts.White

def fit (s : Game) (e : Nat) := s.any fun t => t &&& e == t

theorem fit_iff {s e} : fit s e = true ↔ ∃ t ∈ s, Sub t e := by
  simp [fit,List.any_eq_true,subset_iff]

/-- If a chosen goal in s covers e, it can be re-used without change. -/
theorem add_covered {s g e} (p : fit s e = true) (ok : Safe (g ++ s)) :
    Safe ((e :: g) ++ s) := by
  obtain ⟨d,hd,u⟩ := fit_iff.mp p
  apply safe_mono _ ok
  intro z hz
  rcases List.mem_cons.mp hz with rfl|m
  · exact ⟨d,List.mem_append_right _ hd,u⟩
  · exact ⟨z,m,sub_refl _⟩

def cells (d : ByteArray) (i used e m : Nat) : Nat × Nat × Nat :=
  if m &&& 1 == 0 then
    let a := e ^^^ (e &&& used)
    let x := a.log2
    (x,(a ^^^ bit x).log2,i)
  else (oct d i,oct d (i+1),i+2)

def patch (d : ByteArray) : Game → Game → Nat → Nat → Nat → Option Nat
  | [], _, _, _, i => some i
  | e::g,s,used,m,i =>
    if fit s e then patch d g s used m i
    else
      let (x,y,j) := cells d i used e m
      let p := bit x ||| bit y
      if x != y && used &&& p == 0 && p &&& e == p then
        patch d g (p::s) (p ||| used) (m >>> 1) j
      else none

theorem patch_safe {d g s m i j}
    (ok : patch d g s (support s) m i = some j)
    (v : Safe s) : Safe (g ++ s) := by
  induction g generalizing s m i with
  | nil => exact v
  | cons e g ih =>
    rw [patch] at ok
    split at ok
    next q => exact add_covered q (ih ok v)
    next =>
      generalize cells d i (support s) e m = z at ok
      obtain ⟨x,y,k⟩ := z
      dsimp only at ok
      split at ok
      next test =>
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at test
        obtain ⟨⟨xy,n⟩,q⟩ := test
        have absent : ∀ b, Has (bit x ||| bit y) b → ¬ Has (support s) b := by
          intro b hb a
          have h := has_and.mpr ⟨a,hb⟩
          rw [n] at h
          exact not_has_zero h
        have p := pair_safe xy (absent x (by simp)) (absent y (by simp)) v
        have step := ih ok p
        apply safe_mono _ step
        intro a ha
        rcases List.mem_cons.mp ha with h|h
        · subst a
          exact ⟨_,List.mem_append_right _ List.mem_cons_self,subset_iff.mp q⟩
        · refine ⟨a,?_,sub_refl _⟩
          rcases List.mem_append.mp h with h|h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      next => contradiction

def complete (d : ByteArray) (g s : Game) (i : Nat) :=
  let (m,j) := num d i
  patch d g s (support s) m j

theorem complete_safe {d g s i j} (ok : complete d g s i = some j)
    (h : Safe s) : Safe g := by
  have q := patch_safe ok h
  exact safe_mono (g:=g ++ s) (fun a ha => ⟨a,List.mem_append_left _ ha,sub_refl _⟩) q

#print axioms complete_safe
end Contacts.White
