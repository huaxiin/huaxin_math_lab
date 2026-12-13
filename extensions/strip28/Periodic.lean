import Thin
open Relay Relay.Mark
namespace StripBook.Higher

/- Each representative is the lexicographically least member of its
   orbit. The opposite face is read at the far end of the same block. -/
def catalogue : List Face := [0,1,3,4,5,6,7,8,9,11,13,14,15,18,20,24,26,32].map Short.entry

theorem catalogueOK :
    catalogue.length = 18 ∧
    (states.all fun u => catalogue.any fun v => equivalent v u) = true ∧
    (catalogue.all fun x => states.any fun y => decide (x=y)) = true := by native_decide

theorem loopRepresentative {m : Nat} {u : Face} (z : Link u u m) :
    11 ≤ m ∧ ∃ v ∈ catalogue, Link v v m := by
  have p : Path u u := ⟨m,z⟩
  have k := p.ready.label p.reverse.ready z.start
  refine ⟨Short.minimum k k z,?_⟩
  obtain ⟨v,t,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp catalogueOK.2.1 u k)
  have e : v=u ∨ v=u.mirror ∨ v=u.bar ∨ v=u.bar.mirror := by
    simpa [equivalent,or_assoc] using h
  refine ⟨v,t,?_⟩
  rcases e with rfl|rfl|rfl|rfl
  · exact z
  · exact z.mirror
  · exact z.reverse
  · exact z.reverse.mirror

def Repeating : Prop := ∃ v ∈ catalogue, ∃ m ≥ 11, Link v v m
def LongOrdinary : Prop :=
  ∃ (u : Face) (l : List Face), u.ok ∧ Ready u.bar ∧ Series u l ∧ 37 ≤ l.length+2

theorem repeatIff : LongOrdinary ↔ Repeating := by
  constructor
  · rintro ⟨u,l,ok,b,p,n⟩
    have all : u::l ⊆ states := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|z
      · exact p.ready.label b ok
      exact p.labels z
    have size : (reps horiz).length = 35 := number.2.2.1
    obtain ⟨i,_,j,_,e,f⟩ := collision all (through p.trail) orbits.1 number.2.2.2.2.1
      (by simp only [List.length_cons];omega)
    have t : j=i ∨ j=i.mirror := by simpa [horiz] using f
    obtain ⟨m,z⟩ := closeMirror e t
    obtain ⟨lo,w,hw,zw⟩ := loopRepresentative z
    exact ⟨w,hw,m,lo,zw⟩
  rintro ⟨u,_,m,_,z⟩
  have p : Path u u := ⟨m,z⟩
  have make : ∀ k, Series u (List.replicate k u) := by
    intro k
    induction k with
    | zero => exact p.ready
    | succ k ih =>
      rw [List.replicate_succ]
      exact ⟨p,ih⟩
  exact ⟨u,_,z.start,p.reverse.ready,make 35,by simp⟩

theorem repeatingPlane (t : Repeating) : PlaneDefense := by
  obtain ⟨_,_,_,_,k⟩ := t
  exact cyclePlane ⟨_,k⟩

#print axioms loopRepresentative
#print axioms repeatIff
#print axioms repeatingPlane
end StripBook.Higher

