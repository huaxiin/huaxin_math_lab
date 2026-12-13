import Prepare
open Relay Relay.Mark
namespace Threats.Switch
open Rules E PortLift Correlation
universe u
variable {A : Type u} {L : List (A × Bool) → Prop}

def carrier (p : Board (A × E)) :=
  ∀ i, p (i,b)=black ∧ p (i,c)=black

def freeSite (x : A × Bool) : A × E := (x.1,if x.2 then f else d)
def sample (p : Board (A × E)) (x : A × Bool) := p (freeSite x)

theorem rigid {x y : A × Bool} (h : freeSite x=freeSite y) : x=y := by
  obtain ⟨i,m⟩ := x
  obtain ⟨j,n⟩ := y
  cases m <;> cases n <;> simp_all [freeSite]

theorem simulate {p q : Board (A × E)} {x : A × Bool}
    (t : Turn p (freeSite x) q) : Turn (sample p) x (sample q) :=
  ⟨t.legal,t.attack,fun y n => t.rest (freeSite y) (fun e => n (rigid e)),
    fun y z u v => rigid (t.unique (freeSite y) (freeSite z) u v)⟩

def preset (x : A × E) : Mark := match x.2 with
  | a | e => white
  | b | c => black
  | d | f => free

theorem initialLimit (k : Closed (loss (expansion L)) (Avoid (generated (expansion L)))) :
    Avoid (generated (expansion L)) preset := by
  intro t w h
  obtain ⟨p,v,ready⟩ := prepareFinite k (t.scope.map Prod.fst)
  apply v t w
  rintro ⟨i,j⟩ m
  have r := (ready i).1 (List.mem_map.mpr ⟨(i,j),m,rfl⟩)
  have eq : p (i,j)=preset (i,j) := by
    obtain ⟨ca,cb,cc,cd,ce,cf⟩ := r
    cases j <;> simp [preset,ca,cb,cc,cd,ce,cf]
  rw [eq]
  exact h _ m

theorem toBlack (p : Board (A × E)) (h : carrier p)
    (i : A × Bool) (v : sample p i=black) : dark room p i := by
  obtain ⟨i,s⟩ := i
  rintro ⟨j,u⟩ ⟨e,k⟩
  change j=i at e
  subst j
  obtain ⟨b,c⟩ := h i
  cases s
  · have r : u=E.c ∨ u=d := by simpa [port] using k
    rcases r with rfl|rfl
    · exact c
    exact v
  have r : u=E.b ∨ u=f := by simpa [port] using k
  rcases r with rfl|rfl
  · exact b
  exact v

theorem contract (h : Defends (loss (expansion L))) : Defends (loss L) := by
  let I := Avoid (generated (expansion L))
  have k : Closed (loss (expansion L)) I := by
    refine ⟨atStart.mpr (exactCriterion.mp h),?_,sufficesClose allClosed⟩
    exact fun p s => initial.mp (fun t ht => s t ⟨0,ht⟩)
  let J (q : Board (A × Bool)) := ∃ p, I p ∧ carrier p ∧ q=sample p
  refine ⟨J,⟨preset,initialLimit k,fun _ => ⟨rfl,rfl⟩,?_⟩,?_,?_⟩
  · funext x
    obtain ⟨i,m⟩ := x
    cases m <;> rfl
  · rintro _ ⟨p,v,c,rfl⟩ ⟨g,l,z⟩
    exact k.safe p v ((equivalent L p).mpr
      (.inr ⟨g,l,fun i t => toBlack p c i (z i t)⟩))
  rintro _ ⟨p,v,c,rfl⟩ x e
  obtain ⟨q,w,t⟩ := k.play p v (freeSite x) e
  exact ⟨sample q,⟨q,w,fun i => ⟨keeps t _ (c i).1,keeps t _ (c i).2⟩,rfl⟩,simulate t⟩

/-- Substitution by the six-site F game preserves the existence of a
    defense exactly. This holds without any finiteness hypothesis on
    the type A indexing the pairs of original vertices. -/
theorem expansionIff (L : List (A × Bool) → Prop) :
    Defends (loss (expansion L)) ↔ Defends (loss L) :=
  ⟨contract,expand L⟩

#print axioms initialLimit
#print axioms expansionIff
end Threats.Switch

