import Repeat
open Relay Relay.Mark
namespace StripBook.Higher

/-- The last block only needs one protected end. -/
def Ready (u : Face) : Prop := ∃ n ≥ 6, Wins (tile n ++ face u)
def Series (u : Face) : List Face → Prop
  | [] => Ready u
  | v::vs => Path u v ∧ Series v vs

variable {u v : Face} {l : List Face}

theorem Path.ready (a : Path u v) : Ready u := by
  obtain ⟨n,k⟩ := a
  obtain ⟨I,c⟩ := k.win
  refine ⟨n,k.size,I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  apply c.safe p hp
  rcases List.mem_append.mp hg with e|e
  · exact .inl ⟨g,e,t⟩
  exact .inr (.inl ⟨g,e,t⟩)

theorem Series.ready (p : Series u l) : Ready u := by
  cases l with
  | nil => exact p
  | cons v vs => exact Path.ready (v:=v) (show Path u v ∧ Series v vs from p).1

theorem Series.trail (p : Series u l) : steps u l := by
  induction l generalizing u with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b⟩ := (show Path u v ∧ Series v vs from p)
    exact ⟨a,ih b⟩

theorem Ready.label (a : Ready u) (b : Ready u.bar) (good : u.ok) : u ∈ states := by
  obtain ⟨m,hm,w⟩ := a
  obtain ⟨n,hn,t⟩ := b
  exact survives good (by omega : 4 ≤ m) (by omega : 4 ≤ n) w t

theorem Series.labels (p : Series u l) : l ⊆ states := by
  induction l generalizing u with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨a,b⟩ := (show Path u v ∧ Series v vs from p)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|z
    · have r := a.reverse.ready
      obtain ⟨n,k⟩ := a
      exact b.ready.label r k.stop
    exact ih b z

/-- Eighteen transfers and a terminal single-ended block suffice.
    The remaining labels do not have to be supplied to the filter. -/
theorem nineteenBlocks (p : Series standard l) (n : 19 ≤ l.length+1) :
    HalfEnd ∧ PlaneDefense :=
  eighteenSeams p.labels p.trail (by omega)

/-- With two ordinary outer ends, thirty-seven independent pieces suffice. -/
theorem thirtySevenBlocks (g : u.ok) (b : Ready u.bar) (p : Series u l)
    (n : 37 ≤ l.length+2) : PlaneDefense := by
  have all : u::l ⊆ states := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|z
    · exact p.ready.label b g
    exact p.labels z
  exact thirtySixSeams all p.trail (by simp only [List.length_cons];omega)

theorem seriesFromCycle {u : Face} (a : Path standard u) (b : Path u u)
    (k : Nat) : Series standard (List.replicate (k+1) u) := by
  have loop : ∀ j, Series u (List.replicate j u) := by
    intro j
    induction j with
    | zero => exact b.ready
    | succ j ih =>
      rw [List.replicate_succ]
      exact ⟨b,ih⟩
  rw [List.replicate_succ]
  exact ⟨a,loop k⟩

theorem cCycleIff :
    (∃ l, Series standard l ∧ 19 ≤ l.length+1) ↔
      (∃ v, Path standard v ∧ Path v v) := by
  constructor
  · rintro ⟨xs,s,k⟩
    have mem : standard :: xs ⊆ states := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|z
      · exact orbits.2.2
      exact s.labels z
    have size : (reps equivalent).length = 18 := number.2.2.2.1
    have pw := through s.trail
    obtain ⟨i,hi,j,_,e,b⟩ := collision mem pw orbits.2.1 number.2.2.2.2.2
      (by simp only [List.length_cons];omega)
    have t : (j=i ∨ j=i.mirror) ∨ (j=i.bar ∨ j=i.bar.mirror) := by
      simpa [equivalent,or_assoc] using b
    rcases List.mem_cons.mp hi with rfl|h
    · have f : j=standard ∨ j=standard.mirror := t.elim id id
      have loop := closeMirror e f
      exact ⟨standard,loop,loop⟩
    have a := (List.pairwise_cons.mp pw).1 _ h
    rcases t with h'|(rfl|rfl)
    · exact ⟨i,a,closeMirror e h'⟩
    · have loop : Path standard standard := (a.trans e).trans a.reverse
      exact ⟨standard,loop,loop⟩
    have q : Path standard standard.mirror := (a.trans e).trans a.reverse.mirror
    have loop := closeMirror q (.inr rfl)
    exact ⟨standard,loop,loop⟩
  rintro ⟨u,a,b⟩
  exact ⟨_,seriesFromCycle a b 17,by simp⟩

#print axioms nineteenBlocks
#print axioms thirtySevenBlocks
#print axioms cCycleIff
end StripBook.Higher

