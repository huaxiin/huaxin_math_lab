import Criterion

/- No board geometry or translation invariance is assumed in this file. -/
open Relay Relay.Mark
namespace Threats.Correlation
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}
variable {p q : Board X} {g h a : List X} {x y z : X}

def one (p : Board X) (A : X → Prop) (i : X) := p i ≠ white ∧ (A i → p i = black)
def fits (p : Board X) (g : List X) (A : X → Prop) := ∀ i ∈ g, one p A i
def can (I : Board X → Prop) (g : List X) (A : X → Prop) :=
  ∃ p, I p ∧ fits p g A
def eraseReq (a : List X) (x i : X) := i ∈ a ∧ i ≠ x
def filled (I : Board X → Prop) (g : List X) :=
  ∀ p, I p → ¬ (∀ i ∈ g, p i = black)

/-- A subset of the window, minimal among the forbidden black requirements. -/
structure Core (I : Board X → Prop) (g a : List X) : Prop where
  sub : ∀ i ∈ a, i ∈ g
  miss : ¬ can I g (fun i => i ∈ a)
  release : ∀ x ∈ a, can I g (eraseReq a x)

def critical (I : Board X → Prop) (g : List X) (x : X) :=
  ∃ a, Core I g a ∧ x ∈ a

theorem shrink (v : ∀ i ∈ a, i ∈ g) (m : ¬ can I g (fun i => i ∈ a)) :
    ∃ b, Core I g b ∧ ∀ i ∈ b, i ∈ a := by
  classical
  induction lent : a.length using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases c : ∀ x ∈ a, can I g (eraseReq a x)
    · exact ⟨a,⟨v,m,c⟩,fun _ h => h⟩
    obtain ⟨x,n⟩ := Classical.not_forall.mp c
    have h := Classical.not_imp.mp n
    let b := a.erase x
    have short : b.length < k := by
      have t := List.length_erase_of_mem h.1
      have u := List.length_pos_of_mem h.1
      unfold b
      omega
    have sub : ∀ i ∈ b, i ∈ a := fun _ r => List.mem_of_mem_erase r
    have miss : ¬ can I g (fun i => i ∈ b) := by
      rintro ⟨p,hp,f⟩
      apply h.2
      refine ⟨p,hp,fun i hi => ⟨(f i hi).1,?_⟩⟩
      rintro ⟨hi',ne⟩
      exact (f i hi).2 ((List.mem_erase_of_ne ne).mpr hi')
    obtain ⟨d,u,w⟩ := ih _ short (fun i j => v i (sub i j)) miss rfl
    exact ⟨d,u,fun i e => sub i (w i e)⟩

theorem criticalCell (c : Closed bad I) (v : ∀ i ∈ a, i ∈ g)
    (m : ¬ can I g (fun i => i ∈ a)) : ∃ x, x ∈ a ∧ critical I g x := by
  obtain ⟨b,k,s⟩ := shrink v m
  have n : b ≠ [] := by
    intro e
    apply k.miss
    refine ⟨_,c.empty,?_⟩
    simp [fits,one,e]
  obtain ⟨i,t⟩ := someMember n
  exact ⟨i,s i t,b,k,t⟩

theorem keeps (v : Turn p x q) (i) (b : p i = black) : q i = black := by
  by_cases e : i=x
  · exact e.symm ▸ v.attack
  rcases v.rest i e with a|a
  · exact a.trans b
  cases a.1.symm.trans b

theorem twoCritical (c : Closed bad I) (k : filled I g) :
    ∃ x y, x ∈ g ∧ y ∈ g ∧ x ≠ y ∧ critical I g x ∧ critical I g y := by
  classical
  have m : ¬ can I g (fun i => i ∈ g) := by
    rintro ⟨p,hp,f⟩
    exact k p hp (fun i t => (f i t).2 t)
  obtain ⟨x,mx,hx⟩ := criticalCell c (fun _ h => h) m
  let b := g.filter (fun i => decide (i ≠ x))
  have s : ∀ i, i ∈ b ↔ i ∈ g ∧ i≠x := by simp [b]
  have n : ¬ can I g (fun i => i ∈ b) := by
    rintro ⟨p,hp,f⟩
    have hb (i) (hi : i ∈ g) (ne : i≠x) : p i=black :=
      (f i hi).2 ((s i).mpr ⟨hi,ne⟩)
    cases e : p x with
    | white => exact (f x mx).1 e
    | black =>
      apply k p hp
      intro i hi
      by_cases a : i=x
      · exact a.symm ▸ e
      exact hb i hi a
    | free =>
      obtain ⟨q,hq,t⟩ := c.play p hp x e
      apply k q hq
      intro i hi
      by_cases a : i=x
      · exact a.symm ▸ t.attack
      exact keeps t i (hb i hi a)
  obtain ⟨y,my,hy⟩ := criticalCell c (fun i h => ((s i).mp h).1) n
  obtain ⟨cy,ne⟩ := (s y).mp my
  exact ⟨x,y,mx,cy,Ne.symm ne,hx,hy⟩

/-- A pair on which two black stones never coexist. -/
def excludes (I : Board X → Prop) (i j : X) := ∀ p, I p → p i=black → p j≠black

theorem flip (m : excludes I x y) : excludes I y x := fun p k a b => m p k b a

theorem forced (c : Closed bad I) (m : excludes I x y)
    (hp : I p) (e : p x=black) : p y=white := by
  cases n : p y with
  | white => rfl
  | black => exact False.elim (m p hp e n)
  | free =>
    obtain ⟨q,hq,u⟩ := c.play p hp y n
    exact False.elim (m q hq (keeps u x e) u.attack)

theorem matching (c : Closed bad I) (m : excludes I x y) (n : excludes I x z) : y=z := by
  obtain ⟨p,hp,v⟩ := c.play _ c.empty x rfl
  exact v.unique y z ⟨rfl,forced c m hp v.attack⟩ ⟨rfl,forced c n hp v.attack⟩

theorem together (n : ¬ excludes I x y) : ∃ p, I p ∧ p x=black ∧ p y=black := by
  apply Classical.byContradiction
  intro no
  exact n (fun p hp a b => no ⟨p,hp,a,b⟩)

#print axioms twoCritical
#print axioms matching
end Threats.Correlation

