import Std

/-! The paper's pairing continuation. Cells and winning sets are arbitrary.
    Histories are stored in reverse order. A pair is identified by its
    fixed-point-free involution on the cells which are still empty. -/
namespace StripPair

variable {α : Type}

def Free (M B : List α) (p : α) : Prop := p ∉ M ∧ p ∉ B
def Separate (M B : List α) : Prop := ∀ p ∈ M, p ∉ B
def Wins (E : List (List α)) (M : List α) : Prop := ∃ e ∈ E, ∀ p ∈ e, p ∈ M

def Paired (E : List (List α)) (M B : List α) : Prop :=
  ∃ f : α → α,
    (∀ p, Free M B p → Free M B (f p) ∧ f p ≠ p ∧ f (f p) = p) ∧
    (∀ e ∈ E, (∀ t ∈ e, t ∉ B) →
      ∃ p, Free M B p ∧ p ∈ e ∧ f p ∈ e)

theorem separate_move {M B : List α} {p q : α} (hs : Separate M B)
    (hp : Free M B p) (hq : Free (p :: M) B q) : Separate (p::M) (q::B) := by
  intro v hv hvb
  rcases List.mem_cons.mp hvb with h | h
  · exact hq.1 (h ▸ hv)
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact hp.2 h
    · exact hs v hv h

theorem paired_step {E : List (List α)} {M B : List α} (hs : Separate M B)
    (hc : Paired E M B) (p : α) (hp : Free M B p) :
    ¬Wins E (p::M) ∧ ∃ q, Free (p::M) B q ∧ Paired E (p::M) (q::B) := by
  classical
  obtain ⟨f, mate, cover⟩ := hc
  obtain ⟨hq, hne, hback⟩ := mate p hp
  constructor
  · rintro ⟨e, he, hw⟩
    have active : ∀ t ∈ e, t ∉ B := by
      intro t ht
      rcases List.mem_cons.mp (hw t ht) with rfl | hm
      · exact hp.2
      · exact hs t hm
    obtain ⟨u, hu, hue, hfe⟩ := cover e he active
    obtain ⟨hfu, hdiff, _⟩ := mate u hu
    have h1 := (List.mem_cons.mp (hw u hue)).resolve_right hu.1
    have h2 := (List.mem_cons.mp (hw (f u) hfe)).resolve_right hfu.1
    exact hdiff (h2.trans h1.symm)
  · refine ⟨f p, ⟨by simpa using And.intro hne hq.1, hq.2⟩, f, ?_, ?_⟩
    · intro u hu
      have hm : u ≠ p ∧ u ∉ M := by simpa using hu.1
      have hb : u ≠ f p ∧ u ∉ B := by simpa using hu.2
      obtain ⟨hfu, hd, hu2⟩ := mate u ⟨hm.2, hb.2⟩
      have n1 : f u ≠ p := by
        intro h
        apply hb.1
        calc u = f (f u) := hu2.symm
             _ = f p := congrArg f h
      have n2 : f u ≠ f p := by
        intro h
        apply hm.1
        calc u = f (f u) := hu2.symm
             _ = f (f p) := congrArg f h
             _ = p := hback
      exact ⟨⟨by simpa using And.intro n1 hfu.1, by simpa using And.intro n2 hfu.2⟩,
        hd, hu2⟩
    · intro e he alive
      obtain ⟨u, hu, hue, hfe⟩ := cover e he (fun t ht hb => alive t ht (List.mem_cons_of_mem _ hb))
      have n1 : u ≠ p := by
        rintro rfl
        exact alive (f u) hfe (List.mem_cons_self ..)
      have n2 : u ≠ f p := by
        rintro rfl
        exact alive _ hue (List.mem_cons_self ..)
      exact ⟨u, ⟨by simpa using And.intro n1 hu.1, by simpa using And.intro n2 hu.2⟩, hue, hfe⟩

end StripPair
