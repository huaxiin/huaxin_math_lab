import Init

/- Model the continuation by its winning predicate on any future set
   of Black sites. Old coordinates are masked by outer applications of
   turn, so naming an already occupied site has the effect of a pass.
   White may also name the site just taken, leaving that site black.
   This convention simplifies disjoint subgames on the integer ray. -/
namespace Signal

abbrev Mask := Nat → Prop
abbrev Game := Mask → Prop

def play (x y : Nat) (z : Mask) : Mask :=
  fun i => i=x ∨ (i≠y ∧ z i)

def turn (P : Game) (x y : Nat) : Game := fun z => P (play x y z)
def empty : Mask := fun _ => False

def Can : Nat → Game → Prop
  | 0, P => P empty
  | t+1, P => P empty ∨ ∃ x, ∀ y, Can t (turn P x y)

def Under (P Q : Game) := ∀ z, P z → Q z

theorem now {P : Game} (p : P empty) (t : Nat) : Can t P := by
  cases t with
  | zero => exact p
  | succ n => exact Or.inl p

theorem weaken {P Q : Game} {t : Nat} (r : Under P Q) (h : Can t P) : Can t Q := by
  induction t generalizing P Q with
  | zero => exact r _ h
  | succ t ih =>
    rw [Can] at h ⊢
    rcases h with h | ⟨x,h⟩
    · exact Or.inl (r _ h)
    · exact Or.inr ⟨x,fun y => ih (fun z => r (play x y z)) (h y)⟩

theorem leading {P : Game} {t : Nat} (x : Nat) (h : ∀ y, Can t (turn P x y)) :
    Can (t+1) P := Or.inr ⟨x,h⟩

def Path (a b : Nat) (L R : Prop) : Game := fun z =>
  (L ∧ z a ∧ z (a+1)) ∨ (R ∧ z (b-1) ∧ z b) ∨
  ∃ i, a ≤ i ∧ i+2 ≤ b ∧ z i ∧ z (i+1) ∧ z (i+2)

def Full (a b : Nat) : Game := fun z =>
  (a=b ∧ z a) ∨ Path a b True True z

theorem playSelf {x y : Nat} {z : Mask} : play x y z x := Or.inl rfl
theorem keep {x y i : Nat} {z : Mask} (h : i ≠ y) (p : z i) : play x y z i :=
  Or.inr ⟨h,p⟩
theorem old {x y i : Nat} {z : Mask} (h : i ≠ x) (p : play x y z i) : z i :=
  (p.resolve_left h).2
theorem stop {x y i : Nat} {z : Mask} (a : i=y) (b : i≠x) : ¬play x y z i :=
  fun h => (h.resolve_left b).1 a

theorem last {P : Game} {i : Nat} (h : ∀ z, z i → P z) :
    Can 1 P :=
  leading i (fun w => h (play i w empty) playSelf)

/-- If White went to the right of x, take the whole left interval.
    The vertex just taken supplies its new two-site goal. -/
theorem takeLeft {a b x w : Nat} {R : Prop}
    (s : a < x) (t : x < b) (d : x ≤ w) :
    Under (Full a (x-1)) (turn (Path a b True R) x w) := by
  intro z h
  rcases h with ⟨r,h⟩ | ⟨_,h,j⟩ | ⟨_,h,j⟩ | ⟨i,l,u,h,j,k⟩
  · exact Or.inl ⟨trivial,keep (by omega) h,Or.inl (by omega)⟩
  · by_cases c : x=a+1
    · exact Or.inl ⟨trivial,keep (by omega) h,Or.inl (by omega)⟩
    · exact Or.inl ⟨trivial,keep (by omega) h,keep (by omega) j⟩
  · by_cases c : x=a+1
    · rw [show x-1=a by omega] at j
      exact Or.inl ⟨trivial,keep (by omega) j,Or.inl (by omega)⟩
    · right; right
      refine ⟨x-1-1,by omega,by omega,keep (by omega) h,?_,Or.inl (by omega)⟩
      rw [show x-1-1+1=x-1 by omega]
      exact keep (by omega) j
  · exact Or.inr (Or.inr ⟨i,l,by omega,keep (by omega) h,keep (by omega) j,keep (by omega) k⟩)

theorem takeRight {a b x w : Nat} {L : Prop}
    (s : a < x) (t : x < b) (d : w ≤ x) :
    Under (Full (x+1) b) (turn (Path a b L True) x w) := by
  intro z h
  rcases h with ⟨r,h⟩ | ⟨_,h,j⟩ | ⟨_,h,j⟩ | ⟨i,l,u,h,j,k⟩
  · right; left
    exact ⟨trivial,Or.inl (by omega),keep (by omega) (r ▸ h)⟩
  · by_cases c : b=x+1
    · rw [← c] at h
      exact Or.inr (Or.inl ⟨trivial,Or.inl (by omega),keep (by omega) h⟩)
    · exact Or.inr (Or.inr ⟨x,by omega,by omega,playSelf,keep (by omega) h,keep (by omega) j⟩)
  · by_cases c : b=x+1
    · exact Or.inr (Or.inl ⟨trivial,Or.inl (by omega),keep (by omega) j⟩)
    · exact Or.inr (Or.inl ⟨trivial,keep (by omega) h,keep (by omega) j⟩)
  · exact Or.inr (Or.inr ⟨i,by omega,u,keep (by omega) h,keep (by omega) j,keep (by omega) k⟩)

theorem attack {t m a : Nat} (h : m < 2^t) : Can (t+1) (Full a (a+2*m)) := by
  induction t generalizing a m with
  | zero =>
    simp at h
    subst m
    exact last (i:=a) (fun _ p => Or.inl ⟨by omega,p⟩)
  | succ t ih =>
    by_cases q : m=0
    · subst m
      refine leading a (fun w => now ?_ (t+1))
      exact Or.inl ⟨by omega,playSelf⟩
    rw [Nat.pow_succ] at h
    let u := m/2
    let v := m-u-1
    let x := a+2*u+1
    have ha : a<x := by unfold x;omega
    have hb : x<a+2*m := by unfold x u;omega
    have h₁ := ih (a:=a) (m:=u) (by unfold u;omega)
    have h₂ := ih (a:=x+1) (m:=v) (by unfold v u;omega)
    rw [show x+1+2*v=a+2*m by unfold v x u;omega] at h₂
    rw [show a+2*u=x-1 by unfold x;omega] at h₁
    apply leading x
    intro w
    by_cases f : x≤w
    · exact weaken (fun z u => Or.inr (takeLeft ha hb f z u)) h₁
    · exact weaken (fun z u => Or.inr (takeRight ha hb (by omega : w≤x) z u)) h₂

#print axioms attack
end Signal

