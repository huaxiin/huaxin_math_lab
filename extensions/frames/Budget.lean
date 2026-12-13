import Init

namespace FrameCost

/-- Sum of row surcharges on [t,t+n). -/
def paid (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => paid f t n + f (t+n)

theorem append (f : Nat → Nat) (t u v : Nat) :
    paid f t (u+v) = paid f t u + paid f (t+u) v := by
  induction v with
  | zero => simp [paid]
  | succ v ih =>
    rw [← Nat.add_assoc, paid, ih, paid]
    simp only [Nat.add_assoc]

theorem none {n t : Nat} {f : Nat → Nat} (h : paid f t n = 0) :
    ∀ y, t ≤ y → y < t+n → f y = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [paid] at h
    intro y l u
    by_cases c : y=t+n
    · rw [c]
      omega
    · exact ih (by omega) y l (by omega)

/-- Inspect the first of d+1 disjoint blocks. If it has any positive
    charge, the remaining d blocks see a smaller budget. -/
theorem cleanBlock {d s n t : Nat} {f : Nat → Nat}
    (h : s*(d+1) ≤ n) (b : paid f t n ≤ d) :
    ∃ u, t ≤ u ∧ u+s ≤ t+n ∧ ∀ y, u ≤ y → y < u+s → f y = 0 := by
  induction d generalizing t n with
  | zero =>
    simp only [Nat.zero_add,Nat.mul_one] at h
    exact ⟨t,by omega,by omega,fun y l v => none (by omega : paid f t n = 0) y l (by omega)⟩
  | succ d ih =>
    rw [Nat.mul_add s (d+1) 1, Nat.mul_one] at h
    have e : paid f t s + paid f (t+s) (n-s) ≤ d+1 := by
      rw [← append,Nat.add_sub_of_le (by omega)]
      exact b
    by_cases q : paid f t s = 0
    · exact ⟨t,by omega,by omega,none q⟩
    · obtain ⟨u,a,c,g⟩ := ih (n:=n-s) (t:=t+s) (by omega) (by omega)
      exact ⟨u,by omega,by omega,g⟩

/-- Abstract splice lemma. F h s means that height h and cost s occur.
    The geometric application must provide the tariff and both edits. -/
def Splice (F : Nat → Nat → Prop) (k D M : Nat) : Prop :=
  ∀ h s, 2*k ≤ h → s ≤ M → F h s →
    ∃ f, paid f k (h-2*k) ≤ D ∧
      ∀ u, k ≤ u → u+2*k ≤ h-k →
      (∀ y, u ≤ y → y < u+2*k → f y=0) → F (h-k) s ∧ F (h+k) s

theorem edit {F : Nat → Nat → Prop} {k D M h s : Nat} (g : Splice F k D M)
    (a : 2*k+2*k*(D+1) ≤ h) (v : s ≤ M) (p : F h s) :
    F (h-k) s ∧ F (h+k) s := by
  obtain ⟨f,b,r⟩ := g h s (by omega) v p
  obtain ⟨u,i,j,e⟩ := cleanBlock (s:=2*k) (by omega) b
  exact r u i (by omega) e

theorem eventual {F : Nat → Nat → Prop} {k D M : Nat}
    (g : Splice F k D M) (best : Nat → Nat)
    (valid : ∀ h, F h (best h)) (bound : ∀ h, best h ≤ M)
    (least : ∀ h s, F h s → best h ≤ s)
    (h : Nat) (a : 2*k+2*k*(D+1) ≤ h) : best (h+k)=best h := by
  apply Nat.le_antisymm
  · exact least _ _ (edit g a (bound _) (valid _)).2
  · have p := (edit g (h:=h+k) (by omega) (bound _) (valid _)).1
    rw [Nat.add_sub_cancel] at p
    exact least _ _ p

#print axioms cleanBlock
#print axioms eventual
end FrameCost

