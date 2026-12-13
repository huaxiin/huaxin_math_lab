import Pencil
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k j i l : Nat} {x y z a b c d p q u0 v0 : X}
variable (r : Rule T)
def sharedThin (T : Board X) (k : Nat) (x : X) :=
  ∃ j, j≠k ∧ T.active j x ∧ T.thin j

theorem zeros (f : Nat → Nat) (s : List Nat) (h : ∀ t∈s, f t=0) :
    total s f = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [t1,h _ List.mem_cons_self,ih (fun _ v => h _ (List.mem_cons_of_mem _ v))]

theorem removeNat {x : Nat} {a : List Nat} (f : Nat → Nat) (e : x ∈ a) :
    total a f = f x + total (a.erase x) f := by
  induction a with
  | nil => contradiction
  | cons y a ih =>
    by_cases u : y=x
    · subst y;simp
    rw [List.erase_cons_tail (by simp [u]),t1,t1,ih ((List.mem_cons.mp e).resolve_left (Ne.symm u))]
    omega
theorem orient (h : T.thin k) (v : T.loose k x) : ∃ y a b, T.Block k x y a b := by
  obtain ⟨u,w,a,b,t⟩ := h
  rcases t.secondOnly v with f|f
  · subst u; exact ⟨_,_,_,t⟩
  subst w
  exact ⟨_,_,_,t.rev⟩

end Flex.Board
