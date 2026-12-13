import FanGrid
noncomputable section
open Classical
namespace Flex.Grid
open Board
/-- The targets are intersections of ordinary windows of length r+1 with V.
    In particular V may have holes left by previously played stones. -/
structure Patch (r : Nat) where
  V : List Pt
  E : List Nat
  nv : V.Nodup
  ne : E.Nodup
  w : Nat → Window
  different : ∀ i∈E, ∀ j∈E, w i = w j → i=j

namespace Patch
variable {r : Nat} (P : Patch r)
def line (k : Nat) (p : Pt) := p ∈ P.V ∧ (P.w k).covers r p
def classOf (k : Nat) := (P.w k).phase r
def group (c : Nat) := P.E.filter (fun k => decide (P.classOf k = c))
@[simp] theorem grouped {c k} : k∈P.group c ↔ k∈P.E ∧ P.classOf k = c := by
  simp [group]

structure Protect (P : Patch r) where
  f : Pt → Pt
  g : Pt → Pt
  inv : SetOf Pt → SetOf Pt → Prop
  empty : inv blank blank
  safe : ∀ B W, inv B W → ∀ k∈P.E, (∀ x, P.line k x → ¬W x) →
    near B (P.line k) →
    ∃ x, P.line k x ∧ ¬B x
  move : ∀ B W, inv B W → ∀ x∈P.V, ¬B x → ¬W x →
    ∃ y∈P.V, (y=x ∨ (x≠y ∧ (y=f x ∨ y=g x))) ∧ ¬B y ∧
      inv (played B x) (added W x y)

variable {P} (A : P.Protect)

def frame (A : P.Protect) (c : Nat) : Board Pt where
  L := fun k p => k∈P.group c ∧ P.line k p
  linear := by
    intro k j x y p q u v n
    obtain ⟨e,h⟩ := (P.grouped).mp p.1
    obtain ⟨f,g⟩ := (P.grouped).mp u.1
    exact P.different _ e _ f
      (Window.intersection (h.trans g.symm) p.2.2 q.2.2 u.2.2 v.2.2 n)
  f := A.f
  g := A.g
  V := P.V
  E := P.group c
  nv := P.nv
  ne := P.ne.filter _
  inside := fun h => h.2.1
  spans := fun h => h.1

def localSet (P : Patch r) (B : SetOf Pt) : SetOf Pt := fun x => B x ∧ x∈P.V
theorem insidePlay {x} (u : x∈P.V) (B : SetOf Pt) :
    P.localSet (played B x) = played (P.localSet B) x := by
  funext z
  apply propext
  unfold localSet played
  grind only
theorem insideReply' {y} (u : y∈P.V) (W : SetOf Pt) (x : Pt) :
    P.localSet (added W x y) = added (P.localSet W) x y := by
  funext z
  apply propext
  unfold localSet added
  grind only

def play (A : P.Protect) (c : Nat) : (frame A c).Rule where
  inv B W := A.inv (P.localSet B) (P.localSet W)
  empty := by
    have h : P.localSet blank = blank := by funext z; simp [localSet,blank]
    rw [h];exact A.empty
  safe := by
    intro B W s k e u near0
    obtain ⟨x,h,n⟩ := A.safe _ _ s k (P.grouped.mp e).1
      (fun x m t => u x ⟨e,m⟩ t.1) (by
        obtain ⟨l,d,n⟩ := near0
        exact ⟨l,d,fun x v => (n x v.1).imp_right And.right⟩)
    exact ⟨x,⟨e,h⟩,fun b => n ⟨b,h.1⟩⟩
  move := by
    intro B W s x nb nw
    by_cases e : x∈P.V
    · obtain ⟨y,h,d,v,t⟩ := A.move _ _ s x e (fun a => nb a.1) (fun a => nw a.1)
      exact ⟨y,⟨d,fun b => v ⟨b,h⟩⟩,by rw [insidePlay e,insideReply' h];exact t⟩
    have u : P.localSet (played B x) = P.localSet B := by
      funext z;apply propext
      unfold localSet played
      grind only
    have w : added W x x = W := by funext z;simp [added]
    exact ⟨x,⟨.inl rfl,nb⟩,by rw [u,w];exact s⟩

end Patch
end Flex.Grid
