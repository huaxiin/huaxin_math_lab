import InfinitePairs
open Relay Relay.Mark
namespace Threats.Stretch
open Correlation Intervals
universe u
variable {X : Type u} {I : Board X → Prop} {L : List X → Prop} {l : List X}

/-- A line segment can be reached with all discarded cells black and
    all retained cells empty. No condition is imposed elsewhere. -/
def stripped (I : Board X → Prop) (f : X → Prop) (l : List X) :=
  ∃ q, I q ∧ ∀ i ∈ l, (f i → q i=free) ∧ (¬ f i → q i=black)

def sim (I : Board X → Prop) (f : X → Prop) (l : List X) (p : Board X) :=
  ∃ q, I q ∧ ∀ i ∈ l, (f i → q i=p i) ∧ (¬ f i → q i=black)

def smaller (L : List X → Prop) (f : X → Prop) (l r : List X) :=
  ∃ g, L g ∧ g <:+: l ∧ ∀ i, i ∈ r ↔ i ∈ g ∧ f i

theorem project {f : X → Prop} (c : Closed (loss L) I) (v : stripped I f l) :
    Closed (loss (smaller L f l)) (sim I f l) := by
  classical
  refine ⟨v,?_,?_⟩
  · rintro p ⟨q,t,w⟩ ⟨r,⟨g,h,j,b⟩,m⟩
    apply c.safe q t
    refine ⟨g,h,fun i e => ?_⟩
    by_cases z : f i
    · exact ((w i (j.subset e)).1 z).trans (m i ((b i).mpr ⟨e,z⟩))
    exact (w i (j.subset e)).2 z
  rintro p ⟨q,h,k⟩ x u
  let S := fun i => i ∈ l ∧ f i
  by_cases a : S x
  · have r := ((k x a.1).1 a.2).trans u
    obtain ⟨z,t,b⟩ := c.play q h x r
    let w := fun i => if S i then z i else p i
    have upd (i) (e : New p w i) : New q z i := by
      have iw := e.2
      by_cases y : S i
      · exact ⟨((k i y.1).1 y.2).trans e.1,by simpa [w,y] using iw⟩
      simp [w,y,e.1] at iw
    refine ⟨w,⟨z,t,?_⟩,u,by simp [w,a,b.attack],?_,fun i j g d =>
      b.unique i j (upd i g) (upd j d)⟩
    · intro i e
      refine ⟨fun v => ?_,fun v => keeps b i ((k i e).2 v)⟩
      simp [w,show S i from ⟨e,v⟩]
    intro i e
    by_cases y : S i
    · have same := (k i y.1).1 y.2
      rcases b.rest i e with j|j
      · exact .inl (by simp [w,y,j,same])
      exact .inr ⟨same.symm.trans j.1,by simp [w,y,j.2]⟩
    exact .inl (by simp [w,y])
  let w := fun i => if i=x then black else p i
  have none (i) (e : New p w i) : False := by
    have t := e.2
    by_cases y : i=x <;> simp [w,y,e.1] at t
  refine ⟨w,⟨q,h,?_⟩,u,by simp [w],fun i e => .inl (by simp [w,e]),
    fun i _ k _ => False.elim (none i k)⟩
  intro i e
  refine ⟨fun d => ?_,(k i e).2⟩
  have b : i≠x := fun r => a (r ▸ (show S i from ⟨e,d⟩))
  simp [w,b,(k i e).1 d]

theorem extract {f : X → Prop} (c : Closed (loss L) I) (v : stripped I f l)
    (n : l.Nodup) : ∃ p, Packing l p ∧ (∀ i ∈ cells p, f i) ∧
      ∀ g, (L g ∧ g <:+: l) → covers p g := by
  classical
  let sel (i) := decide (f i)
  let K := fun r => ∃ g, L g ∧ g <:+: l ∧ r=g.filter sel
  have d : Defends (loss K) := by
    apply weaken (L:=smaller L f l) ⟨_,project c v⟩
    rintro r ⟨g,t,w,rfl⟩
    exact ⟨g,t,w,by simp [sel]⟩
  have yes (g) (t : K g) : g <:+: l.filter sel := by
    obtain ⟨r,_,w,rfl⟩ := t
    exact w.filter _
  obtain ⟨p,h,t⟩ := intervalPacking (n.sublist List.filter_sublist) yes d
  refine ⟨p,⟨h.disjoint,fun {_} r => (List.mem_filter.mp (h.inside r)).1⟩,?_,?_⟩
  · intro i u
    simpa [sel] using (List.mem_filter.mp (h.inside u)).2
  rintro g ⟨a,b⟩
  obtain ⟨e,m,u,r⟩ := t _ ⟨g,a,b,rfl⟩
  exact ⟨e,m,(List.mem_filter.mp u).1,(List.mem_filter.mp r).1⟩

theorem split {B : (X → Prop) → Prop} (c : Closed (loss L) I)
    (e : enumerable L) (z : locallyOrdered B L) (f : (X → Prop) → X → Prop)
    (dis : ∀ {A T}, B A → B T → A≠T → ∀ i, f A i → f T i → False)
    (ok : ∀ A, B A → ∀ l, l.Nodup → sits l A → stripped I (f A) l) :
    fixed L := by
  apply compactPairs e
  intro gs t
  obtain ⟨h⟩ := z gs t
  obtain ⟨p,n,_,v⟩ := assemble (L:=L) f dis
    (fun A a l u s => extract c (ok A a l u s) u) h.order h.blocks h.distinct h.valid
  refine ⟨p,by simp,n,?_⟩
  intro g k
  obtain ⟨A,m,r⟩ := h.inside g k
  exact v A m g (t g k) r

#print axioms project
#print axioms extract
#print axioms split
end Threats.Stretch

