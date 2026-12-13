import InfinitePairs
open Relay Relay.Mark
namespace Threats.Lone
open Correlation Intervals
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}
variable {F : (X → Prop) → Prop} {L : List X → Prop}
variable {D : Pattern X → Prop} {g h a : List X} {x : X}

/-- Even when a test can look for the absence of white anywhere in its
    scope, at most one occupied black point is required. -/
def unary (D : Pattern X → Prop) :=
  ∀ t, D t → ∀ i j, hit t i → hit t j → i=j

def solo (I : Board X → Prop) (g : List X) (x : X) :=
  ¬ can I g (fun i => i=x)

def singleOn (I : Board X → Prop) (F : (X → Prop) → Prop) :=
  ∀ A, F A → ∀ g, sits g A → ∀ x, critical I g x → solo I g x

/-- Every minimal black obstruction comes from a rule with exactly that
    set of required stones.  The white-free part of this rule may be smaller. -/
theorem exactRule (k : Core (Avoid D) g a) :
    ∃ t, D t ∧ (∀ i ∈ t.scope, i ∈ g) ∧ ∀ i, hit t i ↔ i ∈ a := by
  classical
  let p : Board X := fun i => if i ∈ g then if i ∈ a then black else free else white
  have m : fits p g (fun i => i ∈ a) := by
    intro i h
    by_cases e : i ∈ a <;> simp [one,p,h,e]
  have z : ¬ Avoid D p := fun q => k.miss ⟨p,q,m⟩
  obtain ⟨t,r⟩ := Classical.not_forall.mp z
  obtain ⟨d,f⟩ := Classical.not_imp.mp r
  have ok := Classical.byContradiction (p := Holds t p) f
  have v (i) (h : i ∈ t.scope) : i ∈ g := by
    apply Classical.byContradiction
    intro n
    exact (ok i h).1 (by simp [p,n])
  have u (i) (h : hit t i) : i ∈ a := by
    have b := (ok i h.1).2 h.2
    apply Classical.byContradiction
    intro e
    simp [p,v i h.1,e] at b
  refine ⟨t,d,v,fun i => ⟨u i,?_⟩⟩
  intro b
  apply Classical.byContradiction
  intro n
  obtain ⟨q,y,w⟩ := k.release i b
  apply y t d
  intro j l
  refine ⟨(w j (v j l)).1,fun e => (w j (v j l)).2 ⟨u j ⟨l,e⟩,?_⟩⟩
  intro r
  subst j
  exact n ⟨l,e⟩

theorem singleton (f : unary D) (u : critical (Avoid D) g x) :
    solo (Avoid D) g x := by
  obtain ⟨a,k,r⟩ := u
  obtain ⟨t,d,_,b⟩ := exactRule k
  rintro ⟨p,h,w⟩
  apply k.miss
  refine ⟨p,h,fun i m => ⟨(w i m).1,fun q => (w i m).2 ?_⟩⟩
  exact f t d i x ((b i).mpr q) ((b x).mpr r)

/-- The reply to the very first attack must be on the specified set. -/
theorem first (v : solo I g x) {q : Board X} (hq : I q)
    (l : Turn (fun _ => free) x q) : ∃ y ∈ g, New (fun _ => free) q y := by
  apply Classical.byContradiction
  intro n
  apply v
  refine ⟨q,hq,fun i m => ⟨fun a => n ⟨i,m,rfl,a⟩,?_⟩⟩
  rintro rfl
  exact l.attack

theorem clash (c : Closed bad I) (v : solo I g x) (w : solo I h x)
    (k : ∀ i, i ∈ g → i ∈ h → i=x) : False := by
  obtain ⟨q,hq,l⟩ := c.play _ c.empty x rfl
  obtain ⟨i,m,t⟩ := first v hq l
  obtain ⟨j,n,r⟩ := first w hq l
  have e := l.unique _ _ t r
  subst j
  have u := k i m n
  subst i
  cases l.attack.symm.trans t.2

theorem noOverlap (c : Closed bad I) (lin : linearFamily F)
    (s : singleOn I F) : independent I F := by
  intro A B u v ne x p q
  have t := inOwner p
  have r := inOwner q
  obtain ⟨g,a,b⟩ := p
  obtain ⟨h,d,e⟩ := q
  exact clash c (s A u g a x b) (s B v h d x e)
    (fun i m n => lin A u B v ne i x (a i m) (d i n) t r)

/-- Single-black cores even just within individual carriers suffice to
    force a pairing.  No upper bound on the other scopes is assumed. -/
theorem localImpliesPairs (lin : linearFamily F) (e : enumerable L) (z : locallyOrdered F L)
    (c : Closed (loss L) I) (s : singleOn I F) : fixed L :=
  byOwners e z c (noOverlap c lin s)

theorem unaryIff (lin : linearFamily F) (e : enumerable L) (z : locallyOrdered F L) :
    (∃ D, unary D ∧ Closed (loss L) (Avoid D)) ↔ fixed L := by
  constructor
  · rintro ⟨D,v,c⟩
    exact localImpliesPairs lin e z c (fun _ _ _ _ _ => singleton v)
  rintro ⟨P,v,w⟩
  refine ⟨ban L P,?_,atStart.mpr ?_,?_,sufficesClose (banClosed _ v)⟩
  · rintro _ ⟨x,y,_,rfl⟩ i j a b
    exact (show i=x from a.2).trans (show j=x from b.2).symm
  · rintro _ ⟨x,y,_,rfl⟩
    exact ⟨x,by simp [side,hit]⟩
  rintro p d ⟨g,k,m⟩
  obtain ⟨x,y,r,a,b⟩ := w _ k
  apply d _ ⟨x,y,⟨r,g,k,a,b⟩,rfl⟩
  intro i t
  have u : p i=black := by
    apply m
    simp [side] at t
    exact t.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)
  exact ⟨by simp [u],fun _ => u⟩

#print axioms exactRule
#print axioms localImpliesPairs
#print axioms unaryIff
end Threats.Lone

