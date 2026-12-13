import Init

/-
For each row, the entries at distance i on the left and at distance
r+1-i on the right are recorded as a pair of propositions. Coordinates
in this file start at zero. Local tests may be performed on a word
extended by dummy letters before and after the finite board.
-/
namespace FrameWord

abbrev Row (r : Nat) := Fin r → Prop × Prop

def Clean {r : Nat} (a : Row r) : Prop :=
  ∀ i, (a i).1 ↔ ¬(a i).2

def Cross {r : Nat} (a b : Row r) : Prop :=
  ∀ i, ((a i).1 ∨ (b i).2) ∧ ((a i).2 ∨ (b i).1)

theorem step {r : Nat} {a b : Row r}
    (ca : Clean a) (cb : Clean b) (d : Cross a b) : a=b := by
  funext i
  obtain ⟨p,q⟩ := d i
  have u := ca i
  have v := cb i
  refine Prod.ext (propext ?_) (propext ?_)
  · exact ⟨fun h => q.resolve_left (u.mp h),fun h => p.resolve_right (v.mp h)⟩
  · constructor
    · intro h
      exact p.resolve_left (fun f => u.mp f h)
    · intro h
      exact q.resolve_right (fun f => v.mp f h)

variable {α : Type}

/-- A test of k+1 consecutive letters, with no reference to the absolute index. -/
def Valid (k : Nat) (test : (Fin (k+1) → α) → Prop) (a : Int → α) : Prop :=
  ∀ i, test (fun j => a (i + (j.val : Int)))

def Twins (k : Nat) (n : Int) (a : Int → α) : Prop :=
  ∀ i, n ≤ i → i < n+k → a i = a (i+k)

theorem twinsOfClean {r k : Nat} {n : Int} {a : Int → Row r}
    (f : ∀ i, n ≤ i → i < n+2*k → Clean (a i))
    (d : ∀ i, n ≤ i → i < n+k → Cross (a i) (a (i+k))) :
    Twins k n a :=
  fun i u v => step (f i u (by omega)) (f (i+k) (by omega) (by omega)) (d i u v)

def erase (k : Nat) (n : Int) (a : Int → α) (i : Int) :=
  if i<n then a i else a (i+k)
def copy (k : Nat) (n : Int) (a : Int → α) (i : Int) :=
  if i<n+k then a i else a (i-k)

theorem eraseValid {k : Nat} {n : Int} {a : Int → α}
    {test : (Fin (k+1) → α) → Prop} (v : Valid k test a) (w : Twins k n a) :
    Valid k test (erase k n a) := by
  intro i
  by_cases h : i<n
  · have E : (fun j : Fin (k+1) => erase k n a (i+j.val)) =
        (fun j : Fin (k+1) => a (i+j.val)) := by
      funext j
      have := j.isLt
      unfold erase
      split
      · rfl
      · exact (w _ (by omega) (by omega)).symm
    rw [E]
    exact v _
  · have E : (fun j : Fin (k+1) => erase k n a (i+j.val)) =
        (fun j : Fin (k+1) => a (i+k+j.val)) := by
      funext j
      unfold erase
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    rw [E]
    exact v _

theorem copyValid {k : Nat} {n : Int} {a : Int → α}
    {test : (Fin (k+1) → α) → Prop} (v : Valid k test a) (w : Twins k n a) :
    Valid k test (copy k n a) := by
  intro i
  by_cases h : i<n+k
  · have E : (fun j : Fin (k+1) => copy k n a (i+j.val)) =
        (fun j : Fin (k+1) => a (i+j.val)) := by
      funext j
      have := j.isLt
      unfold copy
      split
      · rfl
      · have e := w (i+j.val-k) (by omega) (by omega)
        rw [Int.sub_add_cancel] at e
        exact e
    rw [E]
    exact v _
  · have E : (fun j : Fin (k+1) => copy k n a (i+j.val)) =
        (fun j : Fin (k+1) => a (i-k+j.val)) := by
      funext j
      unfold copy
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    rw [E]
    exact v _

#print axioms twinsOfClean
#print axioms eraseValid
#print axioms copyValid
end FrameWord

