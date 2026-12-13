import ArrowGrid
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation
variable {X : Type}

theorem smallest (f : X → Int) (s : List X) (ne : s ≠ []) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases h : s=[]
    · subst s
      exact ⟨a,by simp⟩
    obtain ⟨b,k,m⟩ := ih h
    by_cases v : f a ≤ f b
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro y w
      rcases List.mem_cons.mp w with rfl|r
      · exact Int.le_refl _
      exact Int.le_trans v (m y r)
    refine ⟨b,List.mem_cons_of_mem _ k,?_⟩
    intro y w
    rcases List.mem_cons.mp w with rfl|r
    · omega
    exact m y r

def bothWays (s : List X) (E : X → X → Prop) :=
  ∀ y ∈ s, (∃ x ∈ s, E x y) ∧ ∃ z ∈ s, E y z

/-- Each conflict has a different endpoint as its centre. At the
    leftmost projection there are only two possible centre coordinates. -/
theorem extreme {s : List X} (n : s ≠ []) (C V : X → Int) {E : X → X → Prop}
    (uniq : ∀ x ∈ s, ∀ y ∈ s, x≠y → C x≠C y)
    (length : ∀ x ∈ s, C x-1 ≤ V x ∧ V x ≤ C x+1)
    (mid : ∀ x ∈ s, ∀ y ∈ s, E x y → x≠y ∧ V x + V y = 2*C y)
    (h : bothWays s E) : False := by
  obtain ⟨a,u,m⟩ := smallest V s n
  obtain ⟨⟨k,v,r⟩,⟨b,w,q⟩⟩ := h _ u
  obtain ⟨ka,e⟩ := mid k v a u r
  obtain ⟨ab,f⟩ := mid a u b w q
  have m1 := m k v
  have m2 := m b w
  have c := uniq k v a u ka
  have d := uniq a u b w ab
  have z := length a u
  have t := length b w
  by_cases y : C a=V a
  · obtain ⟨j,l,p⟩ := (h k v).1
    have i := (mid j l k v p).2
    have b1 := m j l
    have b2 := length k v
    have n1 : k≠b := by
      intro eq
      subst k
      omega
    have b3 := uniq k v b w n1
    omega
  obtain ⟨j,l,p⟩ := (h b w).2
  obtain ⟨bj,i⟩ := mid b w j l p
  have t1 := m j l
  have t2 := length j l
  have n1 : j≠a := by
    intro eq
    subst j
    omega
  have t3 := uniq b w j l bj
  have t4 := uniq j l a u n1
  omega

def conflict (p : Table) (x y : Square) := x≠y ∧ onRay p y (p.tip x)
structure Flight (p : Table) (d : Dir) (s : List Square) : Prop where
  line : ∀ x ∈ s, ∀ y ∈ s, coord d x = coord d y
  cuts : ∀ x ∈ s, cross p d x
  tips : ∀ x ∈ s, ∀ y ∈ s, x≠y → p.tip x ≠ p.tip y

variable {p : Table} {d : Dir} {s : List Square}

theorem hasEnd (n : s ≠ []) (v : Flight p d s) :
    ¬ bothWays s (conflict p) := by
  intro h
  have levels (y) (m : y ∈ s) : low d y (p.tip y) := by
    obtain ⟨x,r,b,k⟩ := (h y m).1
    exact lowerOfConflict (v.line x r y m) b (v.cuts x r) (v.cuts y m) (v.tips x r y m b) k
  apply extreme n (along d) (fun a => along d (p.tip a)) _ _ _ h
  · intro x m y l ne e
    exact ne (unique d (v.line x m y l) e)
  · intro x m
    exact stepAlong (p.step x) (outside (v.cuts x m))
  rintro x m y l ⟨ne,e⟩
  exact ⟨ne,midpoint (v.line x m y l) (v.cuts x m) (v.cuts y l)
    (v.tips x m y l ne) (levels x m) (levels y l) e⟩

theorem endpoint (n : s ≠ []) (v : Flight p d s) :
    ∃ x ∈ s, (∀ y ∈ s, x≠y → ¬ onRay p y (p.tip x)) ∨
      (∀ y ∈ s, x≠y → ¬ onRay p x (p.tip y)) := by
  apply Classical.byContradiction
  intro e
  apply hasEnd n v
  intro y m
  constructor
  · apply Classical.byContradiction
    intro k
    exact e ⟨y,m,.inr (fun i l r t => k ⟨i,l,Ne.symm r,t⟩)⟩
  apply Classical.byContradiction
  intro k
  exact e ⟨y,m,.inl (fun i l r t => k ⟨i,l,r,t⟩)⟩

#print axioms extreme
#print axioms endpoint
end Threats.Arrow

