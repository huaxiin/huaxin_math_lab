import Relay
open Relay Relay.Mark
namespace Threats
universe u
variable {X : Type u}

/-- A pattern requires black stones on A and the absence of white stones on S.
    Only the values of A on the finite list S matter. -/
structure Pattern (X : Type u) where
  scope : List X
  req : X → Prop

def Holds (t : Pattern X) (p : Board X) : Prop :=
  ∀ i ∈ t.scope, p i ≠ white ∧ (t.req i → p i = black)

def hit (t : Pattern X) (x : X) := x ∈ t.scope ∧ t.req x

def Easier (a b : Pattern X) :=
  (∀ i ∈ a.scope, i ∈ b.scope) ∧ (∀ i, hit a i → hit b i)

def merge (x : X) (s : List (Pattern X)) : Pattern X :=
  ⟨s.flatMap Pattern.scope, fun i => i ≠ x ∧
    ((∃ t ∈ s, hit t i) ∨ ∀ t ∈ s, i ∈ t.scope)⟩

def Avoid (D : Pattern X → Prop) (p : Board X) :=
  ∀ t, D t → ¬ Holds t p

def common (D : Pattern X → Prop) (x : X) (s : List (Pattern X)) :=
  ∀ t ∈ s, D t ∧ hit t x

def ClosedUnder (D : Pattern X → Prop) : Prop :=
  ∀ x s, s ≠ [] → common D x s → ∃ t, D t ∧ Easier t (merge x s)

def Stable (D : Pattern X → Prop) : Prop :=
  ∀ p, Avoid D p → ∀ x, p x = free → ∃ q, Avoid D q ∧ Turn p x q

theorem entails {a b : Pattern X} {p : Board X}
    (e : Easier a b) (h : Holds b p) : Holds a p := by
  intro i hi
  have m := h i (e.1 i hi)
  exact ⟨m.1,fun r => m.2 (e.2 i ⟨hi,r⟩).2⟩

theorem someMember {α : Type u} {s : List α} (h : s ≠ []) : ∃ t, t ∈ s := by
  cases s with
  | nil => contradiction
  | cons t _ => exact ⟨t,List.mem_cons_self⟩

/-- If all the child patterns are avoidable after the reply,
    at least one white reply must occur in their common intersection. -/
theorem crosses {p q : Board X} {x : X} {s : List (Pattern X)}
    (v : Turn p x q) (n : s ≠ []) (a : Holds (merge x s) p) :
    ∃ t ∈ s, Holds t q := by
  classical
  apply Classical.byContradiction
  intro h
  have whiteCell (t) (ht : t ∈ s) : ∃ y ∈ t.scope, New p q y := by
    apply Classical.byContradiction
    intro no
    refine h ⟨t,ht,?_⟩
    intro i hi
    by_cases eq : i=x
    · subst i
      simp [v.attack]
    have f := a i (List.mem_flatMap.mpr ⟨t,ht,hi⟩)
    have same := (v.rest i eq).resolve_right (fun z => no ⟨i,hi,z⟩)
    rw [same]
    exact ⟨f.1,fun b => f.2 ⟨eq,.inl ⟨t,ht,hi,b⟩⟩⟩
  obtain ⟨t,m⟩ := someMember n
  obtain ⟨y,k,z⟩ := whiteCell t m
  have ne : y≠x := by
    intro e
    subst y
    cases v.attack.symm.trans z.2
  have all (b) (hb : b ∈ s) : y ∈ b.scope := by
    obtain ⟨u,k',z'⟩ := whiteCell b hb
    exact (v.unique u y z' z) ▸ k'
  have loss := (a y (List.mem_flatMap.mpr ⟨t,m,k⟩)).2 ⟨ne,.inr all⟩
  cases loss.symm.trans z.1

theorem mustClose {D : Pattern X → Prop} (h : Stable D) : ClosedUnder D := by
  classical
  intro x s ns c
  let v := merge x s
  let p : Board X := fun i => if i ∈ v.scope then if v.req i then black else free else white
  obtain ⟨b,hb⟩ := someMember ns
  have hx : x ∈ v.scope := List.mem_flatMap.mpr ⟨b,hb,(c b hb).2.1⟩
  have freeX : p x = free := by
    have u : ¬ v.req x := fun r => r.1 rfl
    simp [p,hx,u]
  have fit : Holds v p := by
    intro i hi
    simp only [p,ite_eq_left hi]
    by_cases e : v.req i <;> simp [e]
  apply Classical.byContradiction
  intro none
  have safe : Avoid D p := by
    intro t ht z
    apply none
    refine ⟨t,ht,?_,?_⟩
    · intro i hi
      apply Classical.byContradiction
      intro missed
      exact (z i hi).1 (by simp [p,show i ∉ v.scope from missed])
    rintro i ⟨i1,i2⟩
    have q : p i = black := (z i i1).2 i2
    by_cases a : i ∈ v.scope
    · by_cases b : v.req i
      · exact ⟨a,b⟩
      simp [p,a,b] at q
    simp [p,a] at q
  obtain ⟨q,g,r⟩ := h p safe x freeX
  obtain ⟨t,ht,u⟩ := crosses r ns fit
  exact g t (c t ht).1 u

/-- Select finitely many witnesses, even if the family of patterns is infinite. -/
theorem selectFinite {α : Type u} (xs : List X) (need : X → Prop)
    (ok : α → Prop) (miss : α → X → Prop)
    (h : ∀ i, need i → ∃ t, ok t ∧ miss t i) :
    ∃ ts : List α, (∀ t ∈ ts, ok t) ∧
      ∀ i ∈ xs, need i → ∃ t ∈ ts, miss t i := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons i xs ih =>
    obtain ⟨ts,a,b⟩ := ih
    by_cases u : need i
    · obtain ⟨t,p,q⟩ := h i u
      refine ⟨t::ts,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|m
        · exact p
        exact a c m
      intro j hj d
      rcases List.mem_cons.mp hj with rfl|m
      · exact ⟨t,List.mem_cons_self,q⟩
      obtain ⟨v,hv,l⟩ := b j m d
      exact ⟨v,List.mem_cons_of_mem _ hv,l⟩
    refine ⟨ts,a,?_⟩
    intro j hj d
    rcases List.mem_cons.mp hj with rfl|m
    · contradiction
    exact b j m d

/-- A failed one-round defense has a finite witness. -/
theorem failure {D : Pattern X → Prop} {p : Board X} {x : X}
    (safe : Avoid D p) (hx : p x = free)
    (fail : ¬ ∃ q, Avoid D q ∧ Turn p x q) :
    ∃ s, s ≠ [] ∧ common D x s ∧ Holds (merge x s) p := by
  classical
  let red : Board X := fun i => if i=x then black else p i
  have danger (q) (m : Turn p x q) : ∃ t, D t ∧ Holds t q := by
    apply Classical.byContradiction
    intro none
    exact fail ⟨q, fun t ht a => none ⟨t,ht,a⟩,m⟩
  have stay : Turn p x red := by
    refine ⟨hx,by simp [red],fun i ne => .inl (by simp [red,ne]),?_⟩
    intro i j a b
    have impossible := a.2
    simp only [red] at impossible
    split at impossible
    · contradiction
    cases impossible.symm.trans a.1
  let fires := fun t => D t ∧ Holds t red
  let need := fun y => y≠x ∧ p y=free
  have skip (y) (k : need y) : ∃ t, fires t ∧ y ∉ t.scope := by
    let q : Board X := fun i => if i=y then white else red i
    have v : Turn p x q := by
      refine ⟨hx,by simp [q,red,Ne.symm k.1],?_,?_⟩
      · intro i ne
        by_cases w : i=y
        · subst i; exact .inr ⟨k.2,by simp [q]⟩
        exact .inl (by simp [q,w,red,ne])
      have one (i) (u : New p q i) : i=y := by
        apply Classical.byContradiction
        intro a
        have h := u.2
        simp only [q,ite_eq_right a,red] at h
        split at h
        · contradiction
        cases h.symm.trans u.1
      exact fun i j a b => (one i a).trans (one j b).symm
    obtain ⟨t,ht,f⟩ := danger q v
    have out : y ∉ t.scope := fun m => (f y m).1 (by simp [q])
    refine ⟨t,⟨ht,?_⟩,out⟩
    intro i hi
    have ne : i≠y := fun e => out (e ▸ hi)
    simpa only [q,ite_eq_right ne] using f i hi
  obtain ⟨t,ht,a⟩ := danger red stay
  obtain ⟨ts,good,cover⟩ := selectFinite t.scope need fires (fun u i => i ∉ u.scope) skip
  let s := t::ts
  have all (b) (m : b ∈ s) : fires b := by
    rcases List.mem_cons.mp m with rfl|g
    · exact ⟨ht,a⟩
    exact good b g
  refine ⟨s,by simp [s],?_,?_⟩
  · intro c hc
    obtain ⟨d,r⟩ := all c hc
    refine ⟨d,?_⟩
    apply Classical.byContradiction
    intro h
    apply safe c d
    intro i hi
    by_cases e : i=x
    · subst i
      exact ⟨by rw [hx];decide,fun k => False.elim (h ⟨hi,k⟩)⟩
    simpa [red,e] using r i hi
  intro i hi
  obtain ⟨c,m,n⟩ := List.mem_flatMap.mp hi
  by_cases eq : i=x
  · subst i
    exact ⟨by rw [hx];decide,fun h => False.elim (h.1 rfl)⟩
  have live : p i≠white := by simpa [red,eq] using ((all c m).2 i n).1
  refine ⟨live,?_⟩
  rintro ⟨_,⟨u,h,k⟩|v⟩
  · simpa [red,eq] using ((all u h).2 i k.1).2 k.2
  cases w : p i with
  | black => rfl
  | white => contradiction
  | free =>
    obtain ⟨z,hz,r⟩ := cover i (v t List.mem_cons_self) ⟨eq,w⟩
    exact False.elim (r (v z (List.mem_cons_of_mem _ hz)))

theorem sufficesClose {D : Pattern X → Prop} (h : ClosedUnder D) : Stable D := by
  intro p s x e
  apply Classical.byContradiction
  intro k
  obtain ⟨ts,n,c,u⟩ := failure s e k
  obtain ⟨t,ht,r⟩ := h x ts n c
  exact s t ht (entails r u)

theorem staticTest (D : Pattern X → Prop) : Stable D ↔ ClosedUnder D :=
  ⟨mustClose,sufficesClose⟩

#print axioms staticTest
end Threats

