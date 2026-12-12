import Mirror
open Relay Relay.Mark
namespace StripBook.Higher

/-- Each step requires a real two-ended block. The variable heights
    in different steps need not be the same. -/
def steps (x : Face) : List Face → Prop
  | [] => True
  | y::ys => Path x y ∧ steps y ys

theorem through {x : Face} {l} (k : steps x l) : (x::l).Pairwise Path := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨p,q⟩ := (show Path x y ∧ steps y ys from k)
    have b := ih q
    refine List.pairwise_cons.mpr ⟨?_,b⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|u
    · exact p
    exact p.trans ((List.pairwise_cons.mp b).1 _ u)

def agrees (e : Face → Face → Bool) :=
  states.all fun x => states.all fun y =>
    !(reps e).any (fun z => e x z && e y z) || e y x

theorem orbits : agrees horiz = true ∧ agrees equivalent = true ∧ standard ∈ states := by
  have v : agrees horiz = true ∧ agrees equivalent = true ∧
      states.any (fun x => decide (x=standard)) = true := by native_decide
  obtain ⟨x,hx,k⟩ := List.any_eq_true.mp v.2.2
  exact ⟨v.1,v.2.1,(of_decide_eq_true k) ▸ hx⟩

/- Pigeonhole for a list of successive labels. The representatives are
   allowed to cover the labels many times. -/
theorem short {R : Face → Face → Bool} {l z : List Face}
    (p : l.Pairwise Path) (h : ∀ x ∈ l, ∃ a ∈ z, R x a = true)
    (avoid : ∀ x ∈ l, ∀ y ∈ l, Path x y → ∀ a ∈ z, R x a = true → R y a = true → False) :
    l.length ≤ z.length := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp p
    let rest := z.filter fun a => !(R x a)
    have lt : rest.length < z.length := by
      obtain ⟨a,t,b⟩ := h x (by simp)
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨a,t,by simp [b]⟩
    have cov : ∀ y ∈ xs, ∃ a ∈ rest, R y a = true := by
      intro y hy
      obtain ⟨a,t,b⟩ := h y (List.mem_cons_of_mem _ hy)
      refine ⟨a,List.mem_filter.mpr ⟨t,?_⟩,b⟩
      cases g : R x a
      · rfl
      exact False.elim (avoid x (by simp) y (List.mem_cons_of_mem _ hy) (front y hy) a t g b)
    have r := ih tail cov (fun u hu v hv e a ha =>
      avoid u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) e a
        (List.mem_filter.mp ha).1)
    simp only [List.length_cons]
    omega

theorem collision {R : Face → Face → Bool} {l : List Face} (s : l ⊆ states)
    (p : l.Pairwise Path) (a : agrees R = true) (c : complete R = true)
    (k : (reps R).length < l.length) : ∃ x ∈ l, ∃ y ∈ l, Path x y ∧ R y x = true := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt k
  apply short (R:=R) p
  · intro x hx
    exact List.any_eq_true.mp (List.all_eq_true.mp c x (s hx))
  intro x hx y hy e u hu r t
  have m : ((reps R).any fun z => R x z && R y z) = true :=
    List.any_eq_true.mpr ⟨u,hu,by simp [r,t]⟩
  have z := List.all_eq_true.mp (List.all_eq_true.mp a x (s hx)) y (s hy)
  exact no ⟨x,hx,y,hy,e,by simpa [m] using z⟩

theorem closeMirror {x y : Face} (p : Path x y) (e : y=x ∨ y=x.mirror) : Path x x := by
  rcases e with rfl|rfl
  · exact p
  exact p.trans p.mirror

/-- Thirty-six internal seams suffice for an ordinary independent
    decomposition. This is a count of seams, not a height bound. -/
theorem thirtySixSeams {x : Face} {xs : List Face} (s : x::xs ⊆ states)
    (p : steps x xs) (k : 36 ≤ (x::xs).length) : PlaneDefense := by
  have size : (reps horiz).length = 35 := number.2.2.1
  obtain ⟨i,_,j,_,e,b⟩ := collision s (through p) orbits.1 number.2.2.2.2.1 (by omega)
  have t : j=i ∨ j=i.mirror := by simpa [horiz] using b
  exact cyclePlane (closeMirror e t)

theorem closeComplement {x y : Face}
    (a : x=standard ∨ Path standard x) (e : Path x y)
    (b : equivalent y x = true) : HalfEnd ∧ PlaneDefense := by
  have t : (y=x ∨ y=x.mirror) ∨ (y=x.bar ∨ y=x.bar.mirror) := by
    simpa [equivalent,or_assoc] using b
  rcases a with rfl|a
  · have f : y=standard ∨ y=standard.mirror := t.elim id id
    have loop := closeMirror e f
    exact cycleFromC loop loop
  rcases t with h|(rfl|rfl)
  · exact cycleFromC a (closeMirror e h)
  · have loop : Path standard standard := (a.trans e).trans a.reverse
    exact cycleFromC loop loop
  have q : Path standard standard.mirror := (a.trans e).trans a.reverse.mirror
  have loop := closeMirror q (.inr rfl)
  exact cycleFromC loop loop

/-- For an end, the initial boundary is standard. There are at most
    eighteen joint orbits. Repeating a complementary orbit lets us run a
    reflected prefix back to the standard face. -/
theorem eighteenSeams {xs : List Face} (s : xs ⊆ states)
    (p : steps standard xs) (k : 18 ≤ xs.length) : HalfEnd ∧ PlaneDefense := by
  have h : standard :: xs ⊆ states := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|t
    · exact orbits.2.2
    exact s t
  have size : (reps equivalent).length = 18 := number.2.2.2.1
  have pw := through p
  obtain ⟨i,hi,j,_,e,b⟩ := collision h pw orbits.2.1 number.2.2.2.2.2
    (by simp only [List.length_cons];omega)
  exact closeComplement ((List.mem_cons.mp hi).imp_right ((List.pairwise_cons.mp pw).1 i)) e b

#print axioms thirtySixSeams
#print axioms eighteenSeams
end StripBook.Higher

