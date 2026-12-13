import Intervals
open Relay Relay.Mark
namespace Threats.Intervals
open Correlation
universe u
variable {X : Type u} {L : List X → Prop} {s : Pairs X}
variable {x y z : X} {B : (X → Prop) → Prop}

def paved (L : List X → Prop) :=
  ∃ s : Pairs X, (cells s).Nodup ∧ ∀ g, L g → covers s g

def joined (s : Pairs X) (x y : X) := (x,y) ∈ s ∨ (y,x) ∈ s

theorem endpoint (m : joined s x y) : x ∈ cells s := by
  rcases m with t|t
  · exact List.mem_flatMap.mpr ⟨_,t,by simp⟩
  exact List.mem_flatMap.mpr ⟨_,t,by simp⟩

theorem oneMate (v : (cells s).Nodup) (m : joined s x y) (k : joined s x z) :
    y=z ∧ x≠y := by
  induction s with
  | nil => simp [joined] at m
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    have p : (a::b::cells s).Nodup := v
    obtain ⟨d,g⟩ := List.nodup_cons.mp p
    obtain ⟨n,t⟩ := List.nodup_cons.mp g
    obtain ⟨ab,r⟩ : a≠b ∧ a ∉ cells s := by simpa using d
    have first (i) (h : joined ((a,b)::s) a i) : i=b := by
      unfold joined at h
      rcases h with h|h
      · rcases List.mem_cons.mp h with e|j
        · exact (Prod.mk.inj e).2
        exact False.elim (r (endpoint (.inl j)))
      rcases List.mem_cons.mp h with e|j
      · exact False.elim (ab (Prod.mk.inj e).2)
      exact False.elim (r (endpoint (.inr j)))
    have second (i) (h : joined ((a,b)::s) b i) : i=a := by
      unfold joined at h
      rcases h with h|h
      · rcases List.mem_cons.mp h with e|j
        · exact False.elim (ab (Prod.mk.inj e).1.symm)
        exact False.elim (n (endpoint (.inl j)))
      rcases List.mem_cons.mp h with e|j
      · exact (Prod.mk.inj e).1
      exact False.elim (n (endpoint (.inr j)))
    by_cases h : x=a
    · subst x
      exact ⟨(first y m).trans (first z k).symm,fun e => ab (e.trans (first y m))⟩
    by_cases w : x=b
    · subst x
      exact ⟨(second y m).trans (second z k).symm,fun e => ab (e.trans (second y m)).symm⟩
    have rem (i) (l : joined ((a,b)::s) x i) : joined s x i := by
      rcases l with l|l
      · exact .inl ((List.mem_cons.mp l).resolve_left (fun e => h (Prod.mk.inj e).1))
      exact .inr ((List.mem_cons.mp l).resolve_left (fun e => w (Prod.mk.inj e).2))
    exact ih t (rem y m) (rem z k)

structure Matching (P : X → X → Prop) : Prop where
  sym : ∀ {x y}, P x y → P y x
  uniq : ∀ {x y z}, P x y → P x z → y=z ∧ x≠y

def fixed (L : List X → Prop) :=
  ∃ P, Matching P ∧ ∀ g, L g → ∃ x y, P x y ∧ x ∈ g ∧ y ∈ g

def active (L : List X → Prop) (P : X → X → Prop) (x y : X) :=
  P x y ∧ ∃ g, L g ∧ x ∈ g ∧ y ∈ g

def side (x y : X) : Pattern X := ⟨[x,y],fun i => i=x⟩
def ban (L : List X → Prop) (P : X → X → Prop) (t : Pattern X) :=
  ∃ x y, active L P x y ∧ t = side x y

theorem banClosed (L : List X → Prop) {P : X → X → Prop} (v : Matching P) :
    ClosedUnder (ban L P) := by
  intro i ts n h
  obtain ⟨t,m⟩ := someMember n
  obtain ⟨⟨x,y,⟨j,⟨g,p,u,w⟩⟩,rfl⟩,_,r⟩ := h t m
  change i=x at r
  subst i
  have ne := (v.uniq j j).2
  have both (a) (e : a ∈ ts) : y ∈ a.scope := by
    obtain ⟨⟨b,c,⟨k,_⟩,rfl⟩,_,q⟩ := h a e
    change x=b at q
    subst b
    have f := (v.uniq j k).1
    simp [side,f]
  have mx : x ∈ (merge x ts).scope := List.mem_flatMap.mpr ⟨_,m,by simp [side]⟩
  have my : y ∈ (merge x ts).scope := List.mem_flatMap.mpr ⟨_,m,both _ m⟩
  refine ⟨side y x,⟨y,x,⟨v.sym j,g,p,w,u⟩,rfl⟩,?_,?_⟩
  · intro i hi
    simp [side] at hi
    rcases hi with rfl|rfl
    · exact my
    exact mx
  rintro i ⟨_,eq⟩
  change i=y at eq
  subst i
  exact ⟨my,Ne.symm ne,.inr both⟩

theorem pairingSuffices (d : fixed L)
    (within : ∀ g, L g → ∃ A, B A ∧ sits g A) :
    ∃ I, Closed (loss L) I ∧ separates I B := by
  obtain ⟨P,p,q⟩ := d
  refine ⟨Avoid (ban L P),⟨?_,?_,sufficesClose (banClosed _ p)⟩,?_⟩
  · apply atStart.mpr
    rintro _ ⟨x,y,_,rfl⟩
    exact ⟨x,by simp [side,hit]⟩
  · rintro b good ⟨g,k,r⟩
    obtain ⟨x,y,m,u,v⟩ := q _ k
    apply good _ ⟨x,y,⟨m,g,k,u,v⟩,rfl⟩
    intro i hi
    have blacki : b i = black := by
      apply r
      simp [side] at hi
      rcases hi with rfl|rfl
      · exact u
      exact v
    exact ⟨by simp [blacki],fun _ => blacki⟩
  apply separatesAvoid
  rintro t ⟨x,y,⟨_,⟨g,k,u,v⟩⟩,rfl⟩
  obtain ⟨A,a,b⟩ := within _ k
  refine ⟨A,a,?_⟩
  intro i hi
  simp [side] at hi
  rcases hi with rfl|rfl
  · exact b _ u
  exact b _ v

theorem pavingSuffices (d : paved L)
    (within : ∀ g, L g → ∃ A, B A ∧ sits g A) :
    ∃ I, Closed (loss L) I ∧ separates I B := by
  apply pairingSuffices _ within
  obtain ⟨s,p,q⟩ := d
  refine ⟨joined s,⟨fun {_ _} e => e.symm,fun {_ _ _} h k => oneMate p h k⟩,?_⟩
  intro g k
  obtain ⟨⟨x,y⟩,v,a,b⟩ := q g k
  exact ⟨x,y,.inl v,a,b⟩

#print axioms pairingSuffices
#print axioms pavingSuffices
end Threats.Intervals

