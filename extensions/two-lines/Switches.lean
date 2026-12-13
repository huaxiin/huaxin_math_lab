import Switch
open Relay Relay.Mark
namespace Threats.Switch
open Rules E PortLift

universe u
variable {A : Type u}

def room (i : A × Bool) (x : A × E) : Prop :=
  x.1=i.1 ∧ x.2 ∈ port i.2

def good (p : Board (A × E)) : Prop := ∀ i : A, valid reserve (fun u => p (i,u))

def short (p : Board (A × E)) : Prop :=
  ∃ (i : A) (g : List E), g ∈ goals ∧ ∀ u ∈ g, p (i,u)=black

theorem supply : Supply (@room A) short good := by
  classical
  constructor
  · rintro ⟨i,m⟩
    cases m
    · exact ⟨(i,c),rfl,by simp [port]⟩
    exact ⟨(i,b),rfl,by simp [port]⟩
  · rintro ⟨i,r⟩ ⟨j,s⟩ ⟨k,x⟩ ⟨h,u⟩ ⟨e,v⟩
    simp only at h e u v
    subst i; subst j
    cases r <;> cases s <;> cases x <;> simp_all [port]
  · intro i
    exact show valid reserve (fun _ => free) from by decide +kernel
  · rintro p h ⟨i,g,m,w⟩
    exact localSafe _ (h i) _ m w
  · intro p r h e i
    exact bonus _ _ (h i) (fun j => e (i,j))
  rintro p h ⟨i,x⟩ l
  obtain ⟨q,v,t,n⟩ := localStep _ (h i) x l
  let r (k : A × E) := if k.1=i then q k.2 else p k
  have fresh (j : A) (u : E) (d : New p r (j,u)) : j=i ∧ New (fun k => p (i,k)) q u := by
    by_cases eq : j=i
    · subst j; exact ⟨rfl,d.1,by simpa [r] using d.2⟩
    have y := d.2
    simp [r,eq,d.1] at y
  refine ⟨r,?_,⟨l,?_,?_,?_⟩,?_⟩
  · intro j
    by_cases e : j=i
    · simpa [r,e] using v
    simpa [r,e] using h j
  · simpa [r] using t.attack
  · rintro ⟨j,y⟩ ne
    by_cases e : j=i
    · subst j
      have ny : y≠x := by intro z; subst y; contradiction
      simpa [r,New] using t.rest y ny
    exact .inl (by simp [r,e])
  · rintro ⟨j,y⟩ ⟨k,z⟩ a b
    obtain ⟨rfl,u⟩ := fresh _ _ a
    obtain ⟨rfl,w⟩ := fresh _ _ b
    rw [t.unique _ _ u w]
  rintro ⟨j,m⟩ ⟨e,g⟩ full ⟨k,y⟩ nw
  change i=j at e
  subst j
  have u : ∀ z ∈ port m, q z=black := by
    intro z hx
    simpa [r] using full (i,z) ⟨rfl,hx⟩
  exact n m g u y (fresh k y nw).2

def expansion (L : List (A × Bool) → Prop) (s : List (A × E)) : Prop :=
  (∃ (i : A) (g : List E), g ∈ goals ∧ s = g.map (Prod.mk i)) ∨
  (∃ g, L g ∧ s = g.flatMap (fun i => (port i.2).map (Prod.mk i.1)))

theorem equivalent (L : List (A × Bool) → Prop) (p : Board (A × E)) :
    loss (expansion L) p ↔ short p ∨ lifted room L p := by
  constructor
  · rintro ⟨s,(⟨i,g,k,rfl⟩|⟨g,k,rfl⟩),f⟩
    · exact .inl ⟨i,g,k,fun u m => f _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩
    refine .inr ⟨g,k,?_⟩
    rintro i m ⟨j,x⟩ ⟨e,w⟩
    change j=i.1 at e
    subst j
    exact f _ (List.mem_flatMap.mpr ⟨i,m,List.mem_map.mpr ⟨x,w,rfl⟩⟩)
  rintro (⟨i,g,k,f⟩|⟨g,k,f⟩)
  · refine ⟨_,.inl ⟨i,g,k,rfl⟩,?_⟩
    intro x u
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp u
    exact f y m
  refine ⟨_,.inr ⟨g,k,rfl⟩,?_⟩
  intro x u
  obtain ⟨i,t,m⟩ := List.mem_flatMap.mp u
  obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
  exact f i t _ ⟨rfl,d⟩

theorem expand (L : List (A × Bool) → Prop) (h : Defends (loss L)) :
    Defends (loss (expansion L)) := by
  obtain ⟨I,c⟩ := liftDefense supply L h
  exact ⟨I,c.empty,fun p k t => c.safe p k ((equivalent L _).mp t),c.play⟩

#print axioms supply
#print axioms expand
end Threats.Switch

