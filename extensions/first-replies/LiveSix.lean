import SixGrid
open Relay Relay.Mark
namespace Threats.Short
open Arrow Correlation

def region (a b : Int) (x : Square) :=
  a-1 ≤ x.1 ∧ x.1 ≤ a+12 ∧ b ≤ x.2 ∧ x.2 ≤ b+7

def goals (a b : Int) (g : List Square) :=
  lines g ∧ ∀ i ∈ g, region a b i

def winTwo (a b : Int) (q : Board Square) :=
  ∃ x, region a b x ∧ q x=free ∧ ∀ r, Turn q x r →
    ∃ y, region a b y ∧ r y=free ∧ ∀ s, Turn r y s → loss (goals a b) s

theorem halo (a b : Int) (k : Nat) (t : Int) (u : k<38) (l : 0≤t) (r : t≤7) :
    region a b (atPoint a b k t) := by
  unfold region atPoint
  repeat' split
  all_goals dsimp; omega

theorem used (a b : Int) (k : Nat) (u : k<38) (p : Table) (x)
    (m : x ∈ core a b k ∨ ∃ y ∈ core a b k, x=p.tip y) : region a b x := by
  rcases m with t | ⟨y,j,rfl⟩
  · obtain ⟨i,l,r,rfl⟩ := inside t
    exact halo _ _ _ _ u (by omega) (by omega)
  have h := (p.step y).2
  obtain ⟨i,v,e⟩ := List.mem_map.mp (bounded _ _ _ u _ j)
  have w := List.mem_range.mp v
  cases y with
  | mk c d =>
    simp only [Prod.mk.injEq] at e
    unfold region
    omega

theorem diff (a b : Int) (k : Nat) (i j : Int)
    (e : atPoint a b k i=atPoint a b k j) : i=j := by
  unfold atPoint at e
  repeat' split at e
  all_goals simp only [Prod.mk.injEq] at e <;> omega

theorem tipfree (a b : Int) (k : Nat) (i : Int) (h : i=0 ∨ i=7) :
    atPoint a b k i ∉ core a b k := by
  intro j
  obtain ⟨t,l,r,e⟩ := inside j
  have z := diff _ _ _ _ _ e
  omega

def window (a b : Int) (k : Nat) (r : Int) :=
  pixels fun t => atPoint a b k (r+t)

theorem genuine (a b : Int) (k : Nat) (r : Int) : lines (window a b k r) := by
  by_cases h : k<12
  · refine .inl ⟨a-1+6*(k/6:Nat)+r,b+1+(k%6:Nat),0,.inr (.inl rfl),?_⟩
    unfold window
    congr 1
    funext i
    simp [atPoint,h,Int.add_assoc]
  by_cases j : k<24
  · refine .inr ⟨a+(k:Int)-12,b+r,?_⟩
    unfold window
    congr 1
    funext i
    simp [atPoint,h,j,Int.add_assoc]
  by_cases l : k<31
  · refine .inl ⟨a+(k:Int)-25+r,b+r,1,.inr (.inr rfl),?_⟩
    unfold window
    congr 1
    funext i
    simp [atPoint,h,j,l,Int.add_assoc]
  refine .inl ⟨a+(k:Int)-32+r,b+7-r,-1,.inl rfl,?_⟩
  unfold window
  congr 1
  funext i
  apply Prod.ext <;> simp [atPoint,h,j,l] <;> omega

theorem endGame (a b : Int) (k : Nat) (u : k<38) (q : Board Square)
    (h : ∀ i ∈ core a b k, q i=black)
    (j : Int) (v : j=0 ∨ j=7) (_t : q (atPoint a b k j)=free)
    (s : Board Square) (z : Turn q (atPoint a b k j) s) : loss (goals a b) s := by
  let r := j/7
  refine ⟨window a b k r,⟨genuine _ _ _ _,?_⟩,?_⟩
  · intro i m
    obtain ⟨w,l,y,rfl⟩ := indexOfPixel m
    exact halo _ _ _ _ u (by unfold r;omega) (by unfold r;omega)
  intro i m
  obtain ⟨w,l,y,rfl⟩ := indexOfPixel m
  by_cases e : r+w=j
  · rw [e]; exact z.attack
  apply keeps z
  apply h
  have pos : 1≤r+w ∧ r+w≤6 := by unfold r at *; omega
  exact List.mem_map.mpr ⟨(r+w-1).toNat,List.mem_range.mpr (by omega),
    congrArg (atPoint a b k) (by omega)⟩

theorem forced (a b : Int) (k : Nat) (u : k<38) (q : Board Square)
    (m : oneLeft (core a b k) (face k) q) : winTwo a b q := by
  obtain ⟨x,v,w,r,s⟩ := m
  have ext (i) (j : i=0 ∨ i=7) : q (atPoint a b k i)=free := by
    apply s _ (tipfree a b k i j)
    obtain ⟨t,_,_,rfl⟩ := inside v
    exact constant _ _ _ _ _
  obtain ⟨t,l,f,e⟩ := inside v
  refine ⟨x,e.symm ▸ halo a b k t u (by omega) (by omega),w,?_⟩
  intro q' turn
  have all (i) (h : i ∈ core a b k) : q' i=black := by
    by_cases z : i=x
    · exact z.symm ▸ turn.attack
    exact keeps turn i (r i h z)
  have one : q' (atPoint a b k 0)=free ∨ q' (atPoint a b k 7)=free := by
    have n (i) (j : i=0 ∨ i=7) : atPoint a b k i ≠ x := by
      intro o
      exact tipfree a b k i j (o.symm ▸ v)
    rcases turn.rest _ (n _ (.inl rfl)) with h|h
    · exact .inl (h.trans (ext _ (.inl rfl)))
    rcases turn.rest _ (n _ (.inr rfl)) with g|g
    · exact .inr (g.trans (ext _ (.inr rfl)))
    have y := diff _ _ _ _ _ (turn.unique _ _ h g)
    omega
  rcases one with j|j
  · exact ⟨_,halo a b k 0 u (by decide) (by decide),j,
      endGame a b k u q' all 0 (.inl rfl) j⟩
  exact ⟨_,halo a b k 7 u (by decide) (by decide),j,
    endGame a b k u q' all 7 (.inr rfl) j⟩

#print axioms genuine
#print axioms forced
end Threats.Short

