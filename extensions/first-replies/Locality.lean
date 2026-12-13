import Collision

open Relay Relay.Mark
namespace Threats.Correlation
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}
variable {g h : List X} {t : Pattern X} {x : X} {A B R : X → Prop}
variable {L : (X → Prop) → Prop}

def sits (g : List X) (A : X → Prop) := ∀ i ∈ g, A i
def linearFamily (L : (X → Prop) → Prop) :=
  ∀ A, L A → ∀ B, L B → A ≠ B → ∀ i j, A i → B i → A j → B j → i=j

/-- A finite observation that is impossible jointly but looks possible
    under every individual restriction. -/
def hidden (I : Board X → Prop) (L : (X → Prop) → Prop) (t : Pattern X) :=
  (∀ p, I p → ¬ Holds t p) ∧ ∀ R, L R → visible I t R

/-- Single-block restrictions detect every impossible finite observation. -/
def separates (I : Board X → Prop) (L : (X → Prop) → Prop) :=
  ∀ t, ¬ hidden I L t

def owner (I : Board X → Prop) (A : X → Prop) (x : X) :=
  ∃ g, sits g A ∧ critical I g x

theorem inOwner (m : owner I A x) : A x := by
  obtain ⟨_,s,_,c,n⟩ := m
  exact s _ (c.sub _ n)

theorem trace (l : linearFamily L) (a : L A) (b : L B) (ne : A≠B)
    (u : sits g A) (v : sits h B) (m : meet g h x)
    (q : Joint I g h t) : hidden I L t := by
  classical
  refine ⟨q.impossible,?_⟩
  intro R w
  have ax := u x m.1
  have bx := v x m.2.1
  by_cases e : R=A
  · subst R
    obtain ⟨p,k,f⟩ := q.first
    refine ⟨p,k,?_⟩
    intro i hi z
    apply f i hi
    rcases q.within i hi with r|r
    · exact r
    exact (l A a B b ne i x z (v i r) ax bx).symm ▸ m.1
  by_cases d : R=B
  · subst R
    obtain ⟨p,k,f⟩ := q.second
    refine ⟨p,k,?_⟩
    intro i hi z
    apply f i hi
    rcases q.within i hi with r|r
    · exact (l A a B b ne i x (u i r) z ax bx).symm ▸ m.2.1
    exact r
  have choose (j : List X) (S : X → Prop) (n : L S) (f : sits j S)
      (r : R≠S) (y : x ∈ j) : ∃ i ∈ j, ∀ z ∈ j, R z → z=i := by
    by_cases q : ∃ i ∈ j, R i
    · obtain ⟨i,hi,m⟩ := q
      exact ⟨i,hi,fun z hz t => l R w S n r z i t (f z hz) m (f i hi)⟩
    exact ⟨x,y,fun z hz t => False.elim (q ⟨z,hz,t⟩)⟩
  obtain ⟨i,ig,k⟩ := choose g A a u e m.1
  obtain ⟨j,jh,y⟩ := choose h B b v d m.2.1
  obtain ⟨p,hp,f⟩ := q.pair i ig j jh
  refine ⟨p,hp,?_⟩
  intro z hz rz
  exact f z hz ((q.within z hz).elim (fun r => .inl (k _ r rz)) (fun r => .inr (y _ r rz)))

theorem ownersDisjoint (c : Closed bad I) (l : linearFamily L) (s : separates I L)
    (a : L A) (b : L B) (ne : A≠B) (i) (k : owner I A i) (r : owner I B i) :
    False := by
  have ai := inOwner k
  have bi := inOwner r
  obtain ⟨g,u,d⟩ := k
  obtain ⟨h,v,e⟩ := r
  have mem (f : List X) (y : critical I f i) : i ∈ f := by
    obtain ⟨_,p,w⟩ := y
    exact p.sub i w
  have m : meet g h i := ⟨mem _ d,mem _ e,fun j mg mh =>
    l A a B b ne j i (u _ mg) (v _ mh) ai bi⟩
  obtain ⟨t,j⟩ := collision c m d e
  exact s _ (trace l a b ne u v m j)

/-- A conjunction of local forbidden observations is a special case.
    Place white stones outside the finite scope for the converse test. -/
theorem separatesAvoid {D : Pattern X → Prop}
    (locality : ∀ t, D t → ∃ A, L A ∧ sits t.scope A) :
    separates (Avoid D) L := by
  classical
  rintro t ⟨u,v⟩
  let p : Board X := fun i => if i ∈ t.scope then if t.req i then black else free else white
  have holds : Holds t p := by
    intro i hi
    by_cases r : t.req i <;> simp [p,hi,r]
  apply u p _ holds
  intro z hz f
  obtain ⟨A,a,sa⟩ := locality z hz
  obtain ⟨q,k,m⟩ := v A a
  apply k z hz
  intro i hi
  have r : i ∈ t.scope := by
    apply Classical.byContradiction
    intro n
    exact (f _ hi).1 (by simp [p,n])
  have l := m i r (sa _ hi)
  refine ⟨l.1,?_⟩
  intro b
  have blacki := (f i hi).2 b
  apply l.2
  apply Classical.byContradiction
  intro n
  simp [p,r,n] at blacki

#print axioms trace
#print axioms ownersDisjoint
#print axioms separatesAvoid
end Threats.Correlation

