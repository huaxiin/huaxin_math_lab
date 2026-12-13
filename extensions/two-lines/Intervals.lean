import Paving
import Project
open Relay Relay.Mark
namespace Threats.Intervals
open Correlation
universe u
variable {X : Type u} {L : List X → Prop}
variable {l : List X} {x y : X}

/-- Interval Maker--Breaker on a finite ordered set admits a covering
    pairing whenever it admits a defense. -/
theorem intervalPacking (n : l.Nodup) (w : ∀ g, L g → g <:+: l)
    (d : Defends (loss L)) :
    ∃ p, Packing l p ∧ ∀ g, L g → covers p g := by
  classical
  induction sz : l.length using Nat.strongRecOn generalizing l L with
  | ind m ih =>
    by_cases short : ∃ x y, L [x,y]
    case neg =>
      refine ⟨forever l,periodic l n,?_⟩
      intro g k
      obtain ⟨a,b,e⟩ := w g k
      have two := atLeastTwo d k
      have three : 3 ≤ g.length := by
        cases g with
        | nil => simp at two
        | cons i g =>
          cases g with
          | nil => simp at two
          | cons j g =>
            cases g with
            | nil => exact False.elim (short ⟨i,j,k⟩)
            | cons => simp
      rw [← e]; exact long _ _ _ three
    obtain ⟨x,y,pair⟩ := short
    obtain ⟨a,b,e⟩ := w _ pair
    subst l
    have eq : a ++ [x,y] ++ b = (a++[x]) ++ (y::b) := by simp
    rw [eq] at n w
    obtain ⟨an,bn,dis⟩ := List.nodup_append.mp n
    obtain ⟨an',_,sep⟩ := List.nodup_append.mp an
    obtain ⟨ny,bn'⟩ := List.nodup_cons.mp bn
    have xa : x ∉ a := fun k => sep x k x (by simp) rfl
    have memx : x ∈ a++[x] := by simp
    have xy : x ≠ y := dis x memx y List.mem_cons_self
    have game (q : Board X) (i : q x=black) (j : q y=black) : loss L q :=
      ⟨_,pair,by simp [i,j]⟩
    let K := fun g => after L x y g ∧ g <:+: a
    let H := fun g => after L y x g ∧ g <:+: b
    have c1 : Defends (loss K) := weaken (cut d xy game) (fun _ h => h.1)
    have c2 : Defends (loss H) := weaken (cut d (Ne.symm xy) (fun q i j => game q j i))
      (fun _ h => h.1)
    simp only [List.length_append,List.length_cons,List.length_nil] at sz
    obtain ⟨p,u,f⟩ := ih a.length (by omega) an' (fun g (h : K g) => h.2) c1 rfl
    obtain ⟨q,v,r⟩ := ih b.length (by omega) bn' (fun g (h : H g) => h.2) c2 rfl
    refine ⟨p ++ ((x,y)::q),?_,?_⟩
    · rw [show a++[x,y]++b = a++(x::y::b) by simp]
      rw [← eq,show a++[x,y]++b = a++(x::y::b) by simp] at n
      exact join n u (push _ (List.nodup_append.mp n).2.1 v)
    intro g t
    rcases divide (w g t) with k|k|k
    · exact ⟨(x,y),List.mem_append_right _ List.mem_cons_self,k⟩
    · obtain ⟨z,mz,s⟩ := endClean xa k
      have no : y ∉ g := fun t => dis y (k.subset t) y List.mem_cons_self rfl
      obtain ⟨e,m,u,v⟩ := f z ⟨⟨g,t,no,s⟩,mz⟩
      exact ⟨e,List.mem_append_left _ m,((s _).mp u).1,((s _).mp v).1⟩
    obtain ⟨z,mz,s⟩ := startClean ny k
    have no : x ∉ g := fun t => dis x memx x (k.subset t) rfl
    obtain ⟨e,m,u,v⟩ := r z ⟨⟨g,t,no,s⟩,mz⟩
    exact ⟨e,List.mem_append_right _ (List.mem_cons_of_mem _ m),((s _).mp u).1,((s _).mp v).1⟩

/-- Each line can protect all its listed intervals using only vertices
    critical for that line.  Owners on different lines are disjoint
    whenever individual line restrictions detect all impossible patterns. -/
theorem ownedPacking {bad : Board X → Prop} {I : Board X → Prop} (c : Closed bad I)
    (A : X → Prop) (n : l.Nodup) (s : sits l A)
    (w : ∀ g, L g → g <:+: l ∧ filled I g) :
    ∃ p, Packing l p ∧ (∀ i ∈ cells p, owner I A i) ∧ ∀ g, L g → covers p g := by
  classical
  let f (i) := decide (owner I A i)
  let K := fun z => ∃ g, L g ∧ z = g.filter f
  have d := project c A L (fun g t => ⟨fun i h => s _ ((w g t).1.subset h),(w g t).2⟩)
  have e : Defends (loss K) := by
    apply weaken d
    rintro z ⟨g,t,rfl⟩
    exact ⟨g,t,by simp [f]⟩
  have ints (g) (k : K g) : g <:+: l.filter f := by
    obtain ⟨r,t,rfl⟩ := k
    exact (w r t).1.filter f
  obtain ⟨p,h,j⟩ := intervalPacking (n.sublist List.filter_sublist) ints e
  refine ⟨p,⟨h.disjoint,fun {_} r => (List.mem_filter.mp (h.inside r)).1⟩,?_,?_⟩
  · intro i u
    simpa [f] using (List.mem_filter.mp (h.inside u)).2
  intro g k
  obtain ⟨t,m,a,b⟩ := j _ ⟨g,k,rfl⟩
  exact ⟨t,m,(List.mem_filter.mp a).1,(List.mem_filter.mp b).1⟩

#print axioms intervalPacking
#print axioms ownedPacking
end Threats.Intervals

