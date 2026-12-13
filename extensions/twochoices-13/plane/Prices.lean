import Interference
noncomputable section
open Classical
namespace Flex.Board
universe u v
variable {X : Type u} {Y : Type v} {T : Board X} {x y z : X} {k j : Nat} (r : Rule T)
def total (xs : List X) (f : X → Nat) := (xs.map f).sum
@[simp] theorem t0 (f : X → Nat) : total [] f = 0 := rfl
@[simp] theorem t1 (x : X) (xs : List X) (f : X → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]
theorem join (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x+g x) = total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [t1,t1,t1,ih];omega
theorem exchange (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [t1,t0,t0,Nat.zero_add];exact ih
  | cons x xs ih =>
    rw [t1,ih]
    simp only [t1]
    exact (join ys (f x) (fun y => total xs (fun x => f x y))).symm

theorem monotone {s : List X} {f g : X → Nat} (v : ∀ x∈s, f x ≤ g x) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    rw [t1,t1]
    exact Nat.add_le_add (v x List.mem_cons_self) (ih (fun y h => v _ (List.mem_cons_of_mem _ h)))

theorem remove {a : List X} (f : X → Nat) (e : x ∈ a) :
    total a f = f x + total (a.erase x) f := by
  induction a with
  | nil => contradiction
  | cons y a ih =>
    by_cases u : y=x
    · subst y;simp
    rw [List.erase_cons_tail (by simp [u]),t1,t1,ih ((List.mem_cons.mp e).resolve_left (Ne.symm u))]
    omega

theorem few {a b : List X} (n : a.Nodup) (s : a⊆b) (f : X → Nat) :
    total a f ≤ total b f := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    obtain ⟨v,t⟩ := List.nodup_cons.mp n
    rw [t1,remove f (s List.mem_cons_self)]
    apply Nat.add_le_add_left
    apply ih t
    intro y u
    exact (List.mem_erase_of_ne (show y≠x from fun e => v (e ▸ u))).mpr (s (List.mem_cons_of_mem _ u))

def ind (P : Prop) : Nat := if P then 1 else 0
def units (T : Board X) (k : Nat) (x : X) :=
  if T.active k x then
    if T.alone k x then 4 else if T.major k x then 3 else if T.loan k x then 1 else 2
  else 0

def q (T : Board X) (k : Nat) := total T.V (T.units k)

theorem isolated (a : T.alone k x) : ¬T.splitAt k x := fun b => a.2 b.2
theorem activeLoan (a : T.loan k x) : T.splitAt k x :=
  ⟨a.1,_,(debt a).1,(debt a).2.1.1⟩

theorem noMain (a : T.loose k x) : ¬T.loan k x := fun t => a.2 _ (debt t).2

theorem soloQ (a : T.alone k x) : T.units k x=4 := by simp [units,a.1,a]
theorem mainQ (a : T.major k x) : T.units k x=3 := by
  have n : ¬T.alone k x := fun h => isolated h a.1
  simp [units,n,a,a.1.1]
include r in
theorem loanQ (a : T.loan k x) : T.units k x=1 := by
  have n : ¬T.alone k x := fun h => isolated h (activeLoan a)
  have b : ¬T.major k x := fun h => (debt a).1 (exclusive r (debt a).2 h)
  simp [units,n,b,a,a.1]
theorem looseQ (a : T.loose k x) : T.units k x=2 := by
  have n : ¬T.alone k x := fun h => isolated h a.1
  simp [units,n,a.2 k,noMain a,a.1.1]

theorem contributes (a : T.active k x) : 1≤T.units k x := by
  rw [units,ite_eq_left a]
  split
  · decide
  split
  · decide
  split <;> decide
theorem category (a : T.active k x) :
    T.alone k x ∨ T.major k x ∨ T.loan k x ∨ T.loose k x := by
  by_cases m : ∃ i, i≠k ∧ T.active i x
  · by_cases f : ∃ i, T.major i x
    · obtain ⟨i,v⟩ := f
      by_cases e : i=k
      · subst i;exact .inr (.inl v)
      exact .inr (.inr (.inl ⟨a,i,e,v⟩))
    exact .inr (.inr (.inr ⟨⟨a,m⟩,fun i b => f ⟨i,b⟩⟩))
  exact .inl ⟨a,m⟩

theorem floorQ (a : T.active k x) (b : T.units k x=1) : T.loan k x := by
  rcases category a with h|h|h|h
  · have := soloQ h;omega
  · have := mainQ h;omega
  · exact h
  have := looseQ h;omega

theorem lowV (a : List X) (n : a.Nodup) (s : ∀ x∈a, T.active k x) :
    total a (T.units k) ≤ T.q k :=
  few n (fun {x} e => T.inside (T.site (s x e))) _

theorem exactV (a : List X) (n : a.Nodup) (s : ∀ x∈a, T.active k x)
    (p : T.q k ≤ total a (T.units k)) :
    ∀ x, T.active k x → x∈a := by
  intro x u
  apply Classical.byContradiction
  intro v
  have e := lowV (x::a) (List.nodup_cons.mpr ⟨v,n⟩)
    (T:=T) (k:=k) (List.forall_mem_cons.mpr ⟨u,s⟩)
  rw [t1] at e
  have w := contributes u
  omega

theorem oneOrMore (a : T.active k x) (p : ¬T.loan k x) :
    2 ≤ T.units k x := by
  have := contributes a
  by_cases e : T.units k x=1
  · exact False.elim (p (floorQ a e))
  omega

#print axioms exactV
end Flex.Board
