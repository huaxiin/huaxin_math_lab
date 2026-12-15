module
@[expose] public section
/-! # Asynchronous play and additive upper certificates

A Black input may be followed by a choice of contract (the relation B)
before White uses its one actual move (the relation W). In a product,
Black picks one coordinate per turn, as does White, independently. -/
namespace Contacts

structure Arena where
  S : Type
  I : Type
  good : S → Prop
  cost : S → Nat
  B : S → I → S → Prop
  W : S → S → Prop
  pass : ∀ s, W s s

namespace Arena
def prod (A D : Arena) : Arena where
  S := A.S × D.S
  I := A.I ⊕ D.I
  good s := A.good s.1 ∧ D.good s.2
  cost s := A.cost s.1 + D.cost s.2
  B s i t := match i with
    | .inl x => A.B s.1 x t.1 ∧ t.2 = s.2
    | .inr y => D.B s.2 y t.2 ∧ t.1 = s.1
  W s t := (A.W s.1 t.1 ∧ t.2 = s.2) ∨ (D.W s.2 t.2 ∧ t.1 = s.1)
  pass s := Or.inl ⟨A.pass s.1, rfl⟩

def Closed (A : Arena) (r : Nat) (P : A.S → Prop) :=
  ∀ s, P s → A.good s ∧ A.cost s ≤ r ∧
    ∀ i, ∃ t u, A.B s i t ∧ A.W t u ∧ P u

/-- A total White strategy, expressed by an invariant containing the start. -/
def Wins (A : Arena) (s : A.S) (r : Nat) := ∃ P, P s ∧ A.Closed r P

theorem wins_closed {A s r} (h : Wins A s r) :
    A.good s ∧ A.cost s ≤ r ∧
    ∀ i, ∃ t u, A.B s i t ∧ A.W t u ∧ A.Wins u r := by
  obtain ⟨P,p,cl⟩ := h
  obtain ⟨g,c,step⟩ := cl _ p
  refine ⟨g,c,fun i => ?_⟩
  obtain ⟨t,u,b,w,v⟩ := step i
  exact ⟨t,u,b,w,P,v,cl⟩

/-- One unit of credit is half a possible loss. An odd account can receive
one spare White move (-1) or, when necessary, yield its local reply (+1). -/
structure Funding (A : Arena) (R : A.S → Nat → Prop) : Prop where
  bound : ∀ {s k}, R s k → A.good s ∧ 2*A.cost s ≤ k
  receive : ∀ {s k}, R s k → k%2 = 1 → ∃ u, A.W s u ∧ R u (k-1)
  step : ∀ {s k}, R s k → ∀ i, ∃ t, A.B s i t ∧
    ((∃ u, A.W t u ∧ R u k) ∨ (k%2=1 ∧ R t (k+1)))

theorem funded {A R s k r} (f : Funding A R) (h : R s k) (le : k ≤ 2*r) :
    A.Wins s r := by
  refine ⟨fun s => ∃ k, R s k ∧ k ≤ 2*r,⟨k,h,le⟩,?_⟩
  rintro s ⟨k,t,le⟩
  obtain ⟨g,c⟩ := f.bound t
  refine ⟨g,by omega,fun i => ?_⟩
  obtain ⟨a,b,⟨u,w,q⟩ | ⟨odd,q⟩⟩ := f.step t i
  · exact ⟨a,u,b,w,k,q,le⟩
  · exact ⟨a,a,b,A.pass a,k+1,q,by omega⟩

def together {A D : Arena} (R : A.S → Nat → Prop) (T : D.S → Nat → Prop)
    (s : (A.prod D).S) (n : Nat) :=
  ∃ i j, R s.1 i ∧ T s.2 j ∧ i+j=n

theorem funding_prod {A D R T} (a : Funding A R) (d : Funding D T) :
    Funding (A.prod D) (together (A:=A) (D:=D) R T) where
  bound := by
    rintro ⟨x,y⟩ k ⟨i,j,h,q,rfl⟩
    obtain ⟨ga,ca⟩ := a.bound h
    obtain ⟨gd,cd⟩ := d.bound q
    refine ⟨⟨ga,gd⟩,?_⟩
    change 2*(A.cost x + D.cost y) ≤ i+j
    dsimp at ca cd
    omega
  receive := by
    rintro ⟨x,y⟩ k ⟨i,j,h,q,rfl⟩ odd
    by_cases p : i%2=1
    · obtain ⟨u,w,z⟩ := a.receive h p
      exact ⟨(u,y),Or.inl ⟨w,rfl⟩,i-1,j,z,q,by omega⟩
    · obtain ⟨u,w,z⟩ := d.receive q (by omega)
      exact ⟨(x,u),Or.inr ⟨w,rfl⟩,i,j-1,h,z,by omega⟩
  step := by
    rintro ⟨x,y⟩ k ⟨i,j,h,q,rfl⟩ (b|b)
    · obtain ⟨t,bt,z⟩ := a.step h b
      refine ⟨(t,y),⟨bt,rfl⟩,?_⟩
      rcases z with ⟨u,w,v⟩|⟨p,v⟩
      · exact .inl ⟨(u,y),Or.inl ⟨w,rfl⟩,i,j,v,q,rfl⟩
      · by_cases r : j%2=1
        · obtain ⟨u,w,f⟩ := d.receive q r
          exact .inl ⟨(t,u),Or.inr ⟨w,rfl⟩,i+1,j-1,v,f,by omega⟩
        · exact .inr ⟨by omega,i+1,j,v,q,by omega⟩
    · obtain ⟨t,bt,z⟩ := d.step q b
      refine ⟨(x,t),⟨bt,rfl⟩,?_⟩
      rcases z with ⟨u,w,v⟩|⟨p,v⟩
      · exact .inl ⟨(x,u),Or.inr ⟨w,rfl⟩,i,j,h,v,rfl⟩
      · by_cases r : i%2=1
        · obtain ⟨u,w,f⟩ := a.receive h r
          exact .inl ⟨(u,t),Or.inl ⟨w,rfl⟩,i-1,j+1,f,v,by omega⟩
        · exact .inr ⟨by omega,i,j+1,h,v,rfl⟩

#print axioms funding_prod
end Arena
end Contacts
