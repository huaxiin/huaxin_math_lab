import Stretch
open Relay Relay.Mark
namespace Threats.Program
open Correlation Intervals Stretch
universe u
variable {X : Type u} {I : Board X → Prop} {B : (X → Prop) → Prop}
variable {L : List X → Prop} {A M : X → Prop} {p : X → X} {Z : X → X → Prop}
variable {s l : List X}

open Classical in
noncomputable def write (p : X → X) (q : Board X) (x : X) : Board X :=
  fun i => if i=x then black else if i=p x then white else q i

/-- A self entry denotes a forced pass. All other entries prescribe
    one white move. Only positions with a completely blank zone are
    constrained. Both endpoints are in the zones used below. -/
def conforms (I : Board X → Prop) (M : X → Prop) (p : X → X) (Z : X → X → Prop) :=
  ∀ q, I q → ∀ x, M x → q x=free → q (p x)=free →
    (∀ i, Z x i → q i=free) → I (write p q x)

def retains (M : X → Prop) (p : X → X) (A : X → Prop) (x : X) :=
  A x ∧ (¬ M x ∨ (p x≠x ∧ A (p x)))

def orderable (M : X → Prop) (p : X → X) (Z : X → X → Prop) (A : X → Prop) :=
  ∀ s : List X, s.Nodup → sits s A →
    (∀ x ∈ s, M x ∧ (p x=x ∨ ¬ A (p x))) →
    ∃ t : List X, t.Perm s ∧ t.Pairwise fun x y => ¬ Z y x ∧ ¬ Z y (p x)

theorem submit (c : conforms I M p Z) (w : ∀ y, Z y y ∧ Z y (p y))
    (v : ∀ x ∈ s, M x) (k : s.Pairwise fun x y => ¬ Z y x ∧ ¬ Z y (p x))
    (q : Board X) (u : I q) (f : ∀ x ∈ s, ∀ i, Z x i → q i=free) :
    ∃ r, I r ∧ (∀ x ∈ s, r x=black) ∧
      (∀ i, (∀ x ∈ s, i≠x ∧ i≠p x) → r i=q i) := by
  classical
  induction s generalizing q with
  | nil => exact ⟨q,u,by simp⟩
  | cons a s ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp k
    have up (x) (m : x ∈ s) := List.mem_cons_of_mem a m
    have b := f a List.mem_cons_self
    have h := c q u a (v a List.mem_cons_self) (b a (w a).1) (b _ (w a).2) b
    have safe (x) (m : x ∈ s) (i) (t : Z x i) : write p q a i=free := by
      have l : i≠a := fun r => (before x m).1 (r ▸ t)
      have j : i≠p a := fun r => (before x m).2 (r ▸ t)
      simp [write,l,j,f x (up x m) i t]
    obtain ⟨r,e,g,d⟩ := ih (fun x m => v x (up x m)) rest _ h safe
    refine ⟨r,e,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|t
      · have ag (y) (z : y ∈ s) : x≠y ∧ x≠p y :=
          ⟨fun j => (before y z).1 (j.symm ▸ (w y).1),
           fun j => (before y z).1 (j.symm ▸ (w y).2)⟩
        rw [d x ag]
        simp [write]
      exact g x t
    intro i t
    obtain ⟨l,j⟩ := t a List.mem_cons_self
    rw [d i (fun x m => t x (up x m))]
    simp [write,l,j]

theorem prepare (start : I (fun _ => free)) (c : conforms I M p Z)
    (w : ∀ y, Z y y ∧ Z y (p y)) (jobs : orderable M p Z A)
    (n : l.Nodup) (u : sits l A) : stripped I (retains M p A) l := by
  classical
  let s := l.filter fun x => decide (¬ retains M p A x)
  have test (x) : x ∈ s ↔ x ∈ l ∧ ¬ retains M p A x := by simp [s]
  have h (x) (m : x ∈ s) : M x ∧ (p x=x ∨ ¬ A (p x)) := by
    obtain ⟨t,b⟩ := (test x).mp m
    have j := u x t
    refine ⟨Classical.byContradiction (fun a => b ⟨j,.inl a⟩),?_⟩
    by_cases d : p x=x
    · exact .inl d
    exact .inr (fun k => b ⟨j,.inr ⟨d,k⟩⟩)
  obtain ⟨a,r,o⟩ := jobs s (n.sublist List.filter_sublist)
    (fun x m => u x ((test x).mp m).1) h
  obtain ⟨q,iq,b,f⟩ := submit c w (fun x m => (h x (r.subset m)).1) o
    _ start (fun _ _ _ _ => rfl)
  refine ⟨q,iq,fun x m => ⟨?_,fun e => b x (r.symm.subset ((test x).mpr ⟨m,e⟩))⟩⟩
  intro d
  apply f x
  intro y v
  have ne : x≠y := fun e => ((test y).mp (r.subset v)).2 (e ▸ d)
  refine ⟨ne,?_⟩
  intro eq
  rcases (h y (r.subset v)).2 with same|outside
  · exact ne (eq.trans same)
  exact outside (eq ▸ u x m)

/-- An injection is not needed here. All that is needed is the ability
    to sort the off-line requests and place their two endpoints first. -/
theorem collapse (c : Closed (loss L) I) (lin : linearFamily B)
    (e : enumerable L) (z : locallyOrdered B L)
    (v : conforms I (fun _ => True) p Z) (w : ∀ y, Z y y ∧ Z y (p y))
    (jobs : ∀ A, B A → orderable (fun _ => True) p Z A) : fixed L := by
  refine Stretch.split c e z (retains (fun _ => True) p) ?_
    (fun A b _ n u => prepare c.empty v w (jobs A b) n u)
  rintro A T a t ne i ⟨ax,b⟩ ⟨tx,d⟩
  obtain ⟨j,y⟩ := b.resolve_left (fun f => f trivial)
  exact j (lin A a T t ne _ i y (d.resolve_left (fun f => f trivial)).2 ax tx)

#print axioms prepare
#print axioms collapse
end Threats.Program

