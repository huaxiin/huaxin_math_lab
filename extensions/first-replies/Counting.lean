import Collision
open Relay
namespace Threats.Correlation
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}

def sparsely (W : Nat → List X) (k l : Nat) :=
  ∀ i ∈ W k, i ∈ W l → meet (W k) (W l) i

/-- Pick two marks for each test whenever a mark cannot be used twice. -/
theorem allocation (K : Nat → X → Prop) (ks : List Nat) (nd : ks.Nodup)
    (good : ∀ k ∈ ks, ∃ x y, x≠y ∧ K k x ∧ K k y)
    (no : ∀ k ∈ ks, ∀ l ∈ ks, k≠l → ∀ i, K k i → K l i → False) :
    ∃ s : List X, s.Nodup ∧ s.length = 2*ks.length ∧
      ∀ i ∈ s, ∃ k ∈ ks, K k i := by
  induction ks with
  | nil => exact ⟨[],by simp⟩
  | cons k ks ih =>
    obtain ⟨nm,n⟩ := List.nodup_cons.mp nd
    have up (i) (hi : i ∈ ks) := List.mem_cons_of_mem k hi
    obtain ⟨s,d,v,r⟩ := ih n (fun i u => good i (up i u)) (fun i u j w => no i (up i u) j (up j w))
    obtain ⟨x,y,h,ax,ay⟩ := good k List.mem_cons_self
    have fresh (i) (t : K k i) : i ∉ s := by
      intro e
      obtain ⟨j,jm,u⟩ := r i e
      have ne : k ≠ j := fun eq => nm (eq.symm ▸ jm)
      exact no k List.mem_cons_self j (up _ jm) ne i t u
    refine ⟨x::y::s,?_,?_,?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [h,fresh _ ax],
        List.nodup_cons.mpr ⟨fresh _ ay,d⟩⟩
    · simp only [List.length_cons]; omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl|b
    · exact ⟨k,List.mem_cons_self,ax⟩
    rcases List.mem_cons.mp b with rfl|e
    · exact ⟨k,List.mem_cons_self,ay⟩
    obtain ⟨j,jm,z⟩ := r i e
    exact ⟨j,up _ jm,z⟩

/-- Choose two critical cells per window.  If no two windows are coupled,
    none of the chosen cells can be shared. -/
theorem demand (c : Closed bad I) (W : Nat → List X) (ks : List Nat) (nd : ks.Nodup)
    (good : ∀ k ∈ ks, filled I (W k))
    (sep : ∀ k ∈ ks, ∀ l ∈ ks, k≠l → sparsely W k l)
    (no : ∀ k ∈ ks, ∀ l ∈ ks, k≠l → ¬ coupled I (W k) (W l)) :
    ∃ s : List X, s.Nodup ∧ s.length = 2*ks.length ∧
      ∀ i ∈ s, ∃ k ∈ ks, i ∈ W k ∧ critical I (W k) i := by
  apply allocation (fun k i => i ∈ W k ∧ critical I (W k) i) _ nd
  · intro k t
    obtain ⟨x,y,a,b,e,u,v⟩ := twoCritical c (good k t)
    exact ⟨x,y,e,⟨a,u⟩,b,v⟩
  rintro k j l t n i ⟨a,u⟩ ⟨b,v⟩
  exact no k j l t n (collision c (sep k j l t n i a b) u v)

theorem count (c : Closed bad I) (W : Nat → List X) (ks : List Nat) (nd : ks.Nodup)
    (good : ∀ k ∈ ks, filled I (W k))
    (sep : ∀ k ∈ ks, ∀ l ∈ ks, k≠l → sparsely W k l)
    (board : List X) (inside : ∀ k ∈ ks, ∀ i ∈ W k, i ∈ board)
    (big : board.length < 2*ks.length) :
    ∃ k ∈ ks, ∃ l ∈ ks, k≠l ∧ coupled I (W k) (W l) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,d,v,r⟩ := demand c W ks nd good sep
    (fun k hk l hl ne f => no ⟨k,hk,l,hl,ne,f⟩)
  have sub : s ⊆ board := by
    intro i hi
    obtain ⟨k,hk,m,_⟩ := r i hi
    exact inside _ hk i m
  have t := d.length_le_of_subset sub
  omega

/-- Even deleting a list of r windows cannot remove all instances if
    twice the number left is greater than the number of cells. -/
theorem trim (ks skip : List Nat) (d : ks.Nodup) :
    ∃ a : List Nat, a.Nodup ∧ (∀ i ∈ a, i ∈ ks ∧ i ∉ skip) ∧
      ks.length ≤ a.length + skip.length := by
  induction skip generalizing ks with
  | nil => exact ⟨ks,d,by simp⟩
  | cons j js ih =>
    obtain ⟨a,e,k,n⟩ := ih (ks.erase j) (List.Nodup.erase _ d)
    refine ⟨a,e,?_,?_⟩
    · intro i v
      have z := k i v
      have b := List.mem_of_mem_erase z.1
      refine ⟨b,?_⟩
      intro m
      rcases List.mem_cons.mp m with rfl|y
      · exact List.Nodup.not_mem_erase d z.1
      exact z.2 y
    simp only [List.length_cons]
    by_cases m : j ∈ ks
    · have g := List.length_erase_of_mem m
      omega
    rw [List.erase_of_not_mem m] at n
    omega

#print axioms count
end Threats.Correlation

