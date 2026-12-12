import First
namespace StripBook
open Relay Relay.Mark
abbrev Side := Nat ⊕ Nat

def Hard (A : Family) (d : Nat) (p : Board Nat) : Prop :=
  ∃ e ∈ A, ∀ j ∈ e, j ≠ d ∧ p j = black
def Soft (A : Family) (d : Nat) (p : Board Nat) : Prop :=
  ∃ e ∈ A, ∀ j ∈ e, j = d ∨ p j = black

theorem softMono (A : Family) (d : Nat) : BlackMono (Soft A d) := by
  rintro p q h ⟨e,he,u⟩
  exact ⟨e,he,fun j hj => (u j hj).imp (fun t => t) (h j)⟩

def artificial (d : Nat) : Option Nat → Option Nat
  | none => some d
  | some x => if x=d then none else some x

theorem extendWin {A : Family} (d : Nat) (a : Wins A) :
    Defends (extended (Hard A d) (Soft A d)) := by
  refine pull (artificial d) ?_ ?_ a
  · intro i k j h g
    cases i <;> cases k <;> simp [artificial] at h g ⊢
    · exact g.1 (g.2.trans h.symm)
    · exact h.1 (h.2.trans g.symm)
    · exact h.2.trans g.2.symm
  · intro p q t u
    have get (i) (hi : i ≠ d) : real q i = p i := t (some i) i (by simp [artificial,hi])
    rcases u with ⟨e,he,r⟩ | ⟨b,e,he,r⟩
    · exact ⟨e,he,fun i hi => (get i (r i hi).1).symm.trans (r i hi).2⟩
    · refine ⟨e,he,?_⟩
      intro i hi
      by_cases z : i = d
      · subst i; exact (t none d rfl).symm.trans b
      exact (get i z).symm.trans ((r i hi).resolve_left z)

/- A finite list supplies possible names for the cells. A name may be used
   at most once even on adversarial input: keep only its first occurrence. -/
def visit (m : List (Option Side)) (i : Nat) : Option Side :=
  match m[i]?.join with
  | none => none
  | some j => if m.idxOf (some j) = i then some j else none

theorem visitInj (m : List (Option Side)) : PartialInj (visit m) := by
  have key (i : Nat) (j : Side) (h : visit m i = some j) : m.idxOf (some j) = i := by
    unfold visit at h
    split at h
    · contradiction
    · rename_i v _
      split at h
      · cases h; assumption
      · contradiction
  exact fun i k j a b => (key i j a).symm.trans (key k j b)

local instance : DecidableEq Side :=
  fun x y => by
    cases x <;> cases y <;> simp <;> infer_instance

def hardOK (L : List Side) (tag : Nat → Side) (A : Family) (d : Nat) : Bool :=
  A.any fun e => e.all fun j => (j != d) && (L.any fun i => decide (i = tag j))
def softOK (L : List Side) (tag : Nat → Side) (A : Family) (d : Nat) : Bool :=
  A.any fun e => e.all fun j => (j == d) || (L.any fun i => decide (i = tag j))
def cutOK (m : List (Option Side)) (A B F : Family) (d t : Nat) : Bool :=
  F.all fun g =>
    let L := g.filterMap (visit m)
    hardOK L .inl A d || hardOK L .inr B t ||
      (softOK L .inl A d && softOK L .inr B t)

theorem cut {m : List (Option Side)} {A B F : Family} {d t : Nat}
    (ok : cutOK m A B F d t = true) (a : Wins A) (b : Wins B) : Wins F := by
  refine pull (visit m) (visitInj m) ?_
    (relay (softMono A d) (softMono B t) (extendWin d a) (extendWin t b))
  rintro p q hp ⟨g,hg,f⟩
  let L := g.filterMap (visit m)
  have label (j : Side) (hj : j ∈ L) : p j = black := by
    obtain ⟨i,hi,s⟩ := List.mem_filterMap.mp hj
    exact (hp i j s).symm.trans (f i hi)
  have hard (tag : Nat → Side) (U : Family) (v : Nat)
      (h : hardOK L tag U v = true) : Hard U v (p ∘ tag) := by
    obtain ⟨e,he,u⟩ := List.any_eq_true.mp h
    refine ⟨e,he,?_⟩
    intro i hi
    have k : i ≠ v ∧ tag i ∈ L := by simpa using List.all_eq_true.mp u i hi
    exact ⟨k.1,label (tag i) k.2⟩
  have soft (tag : Nat → Side) (U : Family) (v : Nat)
      (h : softOK L tag U v = true) : Soft U v (p ∘ tag) := by
    obtain ⟨e,he,u⟩ := List.any_eq_true.mp h
    refine ⟨e,he,?_⟩
    intro i hi
    have k : i = v ∨ tag i ∈ L := by simpa using List.all_eq_true.mp u i hi
    exact k.imp (fun z => z) (label (tag i))
  have z := List.all_eq_true.mp ok g hg
  simp only [Bool.or_eq_true,Bool.and_eq_true] at z
  rcases z with (h|h) | ⟨r,s⟩
  · exact .inl (hard .inl A d h)
  · exact .inr (.inl (hard .inr B t h))
  · exact .inr (.inr ⟨soft .inl A d r,soft .inr B t s⟩)

#print axioms cut
end StripBook

