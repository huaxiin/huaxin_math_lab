import Criterion
open Relay Relay.Mark
namespace Threats.Group
universe u v w
variable {X : Type u} {Y : Type v} {A : Type w}

/-- After the first black x, play mate x x, then use the involution
    mate x. A covered goal either contains this first white or contains
    an entire pair. -/
structure SwitchPair (G : List X → Prop) (mate : X → X → X) : Prop where
  away : ∀ x i, mate x i ≠ i
  back : ∀ x i, mate x (mate x i) = i
  hit : ∀ x g, G g → mate x x ∈ g ∨ ∃ i ∈ g, mate x i ∈ g

def booked (mate : X → X → X) (p : Board X) :=
  (∀ i, p i = free) ∨ ∃ x, p (mate x x) = white ∧ ∀ i, p i = black → p (mate x i) = white

theorem setMatching [Nonempty X] {G : List X → Prop} {mate : X → X → X} (b : SwitchPair G mate) :
    Closed (loss G) (booked mate) := by
  classical
  refine ⟨Or.inl (fun _ => rfl),?_,?_⟩
  · rintro p (hp|⟨x,a,c⟩) ⟨g,m,t⟩
    · obtain ⟨x⟩ := (inferInstance : Nonempty X)
      rcases b.hit x g m with u|⟨i,u,_⟩
      · cases (hp _).symm.trans (t _ u)
      · cases (hp _).symm.trans (t _ u)
    rcases b.hit x g m with u|⟨i,u,v⟩
    · cases a.symm.trans (t _ u)
    cases (c _ (t _ u)).symm.trans (t _ v)
  intro p h i t
  obtain ⟨x,k,r⟩ : ∃ x, (x=i ∨ p (mate x x)=white) ∧
      ∀ j, p j=black → p (mate x j)=white := by
    rcases h with u|⟨x,a,c⟩
    · exact ⟨i,.inl rfl,fun j e => by cases (u _).symm.trans e⟩
    exact ⟨x,.inr a,c⟩
  let q : Board X := fun j => if j=i then black else if j=mate x i then white else p j
  have fresh : p (mate x i) ≠ black := by
    intro a
    have d := r _ a
    rw [b.back,t] at d
    contradiction
  have keep : ∀ j, p j=white → q j=white := by
    intro j e
    have n : j ≠ i := by intro l; subst j; cases e.symm.trans t
    simp [q,n,e]
  have wi : q (mate x i)=white := by simp [q,b.away]
  have new_at : ∀ j, New p q j → j=mate x i := by
    intro j e
    by_cases v : j=mate x i
    · exact v
    have w := e.2
    by_cases l : j=i <;> simp [q,l,v,e.1] at w
  refine ⟨q,.inr ⟨x,?_,?_⟩,t,by simp [q],?_,?_⟩
  · rcases k with rfl|e
    · exact wi
    exact keep _ e
  · intro j g
    by_cases z : j=i
    · subst j; exact wi
    by_cases v : j=mate x i
    · subst j; cases wi.symm.trans g
    exact keep _ (r _ (by simpa [q,z,v] using g))
  · intro j n
    by_cases e : j=mate x i
    · subst j
      cases l : p (mate x i) with
      | free => exact .inr ⟨l,wi⟩
      | black => exact False.elim (fresh l)
      | white => exact .inl wi
    exact .inl (by simp [q,n,e])
  exact fun a z ha hz => (new_at a ha).trans (new_at z hz).symm

/-- Disjoint copies of a local game. Unused sites are allowed. -/
theorem assemble (loc : A → X → Y) (inj : ∀ j i k t, loc j i = loc k t → j=k ∧ i=t)
    {G : List X → Prop} {L : List Y → Prop}
    (covers : ∀ g, L g → ∃ j f, G f ∧ ∀ i ∈ f, loc j i ∈ g)
    (b : Defends (loss G)) : Defends (loss L) := by
  classical
  obtain ⟨I,h⟩ := b
  let J (r : Board Y) := ∀ j, I (r ∘ loc j)
  refine ⟨J,fun _ => h.empty,?_,?_⟩
  · rintro p u ⟨g,w,t⟩
    obtain ⟨j,f,y,z⟩ := covers g w
    exact h.safe _ (u j) ⟨f,y,fun i m => t _ (z i m)⟩
  intro p hp x v
  by_cases inside : ∃ j i, loc j i=x
  · obtain ⟨j,i,rfl⟩ := inside
    obtain ⟨q,s,t⟩ := h.play _ (hp j) i v
    let W (z : Y) := ∃ a, loc j a=z ∧ New (p ∘ loc j) q a
    let r := fun z => if z=loc j i then black else if W z then white else p z
    have witness : ∀ z, New p r z → W z := by
      intro z l
      by_cases u : W z
      · exact u
      have w := l.2
      by_cases m : z=loc j i <;> simp [r,u,m,l.1] at w
    have own : r ∘ loc j=q := by
      funext a
      by_cases l : a=i
      · subst a; simp [r,t.attack]
      have n : loc j a ≠ loc j i := fun e => l (inj _ _ _ _ e).2
      rcases t.rest a l with u|u
      · have nw : ¬ W (loc j a) := by
          rintro ⟨b,m,y⟩
          have re := (inj _ _ _ _ m).2
          subst b; cases y.2.symm.trans (u.trans y.1)
        simp [r,n,nw,u]
      have yes : W (loc j a) := ⟨a,rfl,u⟩
      simp [r,n,yes,u.2]
    refine ⟨r,?_,v,by simp [r],?_,?_⟩
    · intro k
      by_cases jk : j=k
      · subst k; rw [own]; exact s
      have apart : r ∘ loc k=p ∘ loc k := by
        funext a
        have n : loc k a ≠ loc j i := fun e => jk (inj _ _ _ _ e.symm).1
        have m : ¬ W (loc k a) := fun ⟨_,e,_⟩ => jk (inj _ _ _ _ e).1
        simp [r,m,n]
      rw [apart]; exact hp k
    · intro z n
      by_cases w : W z
      · right
        refine ⟨?_,by simp [r,n,w]⟩
        obtain ⟨a,rfl,l⟩ := w
        exact l.1
      exact .inl (by simp [r,n,w])
    intro y z a c
    obtain ⟨u,rfl,ku⟩ := witness y a
    obtain ⟨w,rfl,kw⟩ := witness z c
    exact congrArg (loc j) (t.unique _ _ ku kw)
  let r := fun z => if z=x then black else p z
  refine ⟨r,?_,v,by simp [r],fun i n => .inl (ite_eq_right n),?_⟩
  · intro j
    have e : r ∘ loc j=p ∘ loc j := by
      funext i
      exact ite_eq_right (show loc j i ≠ x from fun y => inside ⟨j,i,y⟩)
    rw [e]; exact hp j
  intro i a v _
  have w := v.2
  by_cases n : i=x <;> simp [r,n,v.1] at w

#print axioms setMatching
#print axioms assemble
end Threats.Group

