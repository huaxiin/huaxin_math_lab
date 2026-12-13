import LineGame
namespace Signal

/-- The adjacent matching leaving the even site 2*j uncovered. -/
def Matched (j i : Nat) : Prop :=
  (i%2=0 ∧ i<2*j) ∨ (i%2=1 ∧ 2*j<i)

def Paired (j : Nat) : Game := fun z => ∃ i, Matched j i ∧ z i ∧ z (i+1)

def Reply (j x y : Nat) : Prop :=
  ∀ i, Matched j i → (i=x → y=i+1) ∧ (i+1=x → y=i)

theorem pairStep {j x y : Nat} (a : Reply j x y) :
    Under (turn (Paired j) x y) (Paired j) := by
  rintro z ⟨i,g,p,q⟩
  obtain ⟨u,v⟩ := a _ g
  refine ⟨i,g,?_,?_⟩
  · rcases p with p|p
    · exact False.elim (stop (u p).symm (by omega) q)
    · exact p.2
  · rcases q with q|q
    · exact False.elim (stop (v q).symm (by omega) p)
    · exact q.2

theorem reply_exists (j x : Nat) : ∃ y, Reply j x y := by
  by_cases h : Matched j x
  · refine ⟨x+1,?_⟩
    unfold Reply
    unfold Matched at *
    intro i t
    omega
  · refine ⟨x-1,?_⟩
    unfold Reply
    unfold Matched at *
    intro i t
    omega

theorem noPair (j t : Nat) : ¬Can t (Paired j) := by
  have e : ¬Paired j empty := by simp [Paired,empty]
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [Can]
    rintro (p|⟨x,h⟩)
    · exact e p
    · obtain ⟨y,r⟩ := reply_exists j x
      exact ih (weaken (pairStep r) (h y))

/-- For each candidate j in [l,r], a win must either contain a
    complete pair or include the distinguished even site and its
    neighbours that are still strictly inside the candidate interval. -/
def Trap (l r : Nat) (P : Game) : Prop :=
  ∀ j, l≤j → j≤r → ∀ z, P z →
    Paired j z ∨ (z (2*j) ∧ (l<j → z (2*j-1)) ∧ (j<r → z (2*j+1)))

theorem beginTrap (m : Nat) : Trap 0 m (Full 0 (0+2*m)) := by
  intro j _ u z p
  unfold Paired Matched
  rcases p with ⟨m0,g⟩|⟨_,g,k⟩|⟨_,g,k⟩|⟨i,_,v,g,k,h⟩
  · right
    rw [show 2*j=0 by omega]
    exact ⟨g,by omega,by omega⟩
  · by_cases t : j=0
    · subst j
      exact Or.inr ⟨g,by omega,fun _ => k⟩
    · exact Or.inl ⟨0,by omega,g,k⟩
  · by_cases t : j=m
    · subst j
      simp only [Nat.zero_add] at g k
      exact Or.inr ⟨k,fun _ => g,by omega⟩
    · exact Or.inl ⟨0+2*m-1,by omega,g,by rw [Nat.sub_add_cancel (by omega)];exact k⟩
  · by_cases t : i+1=2*j
    · right
      rw [← t]
      exact ⟨k,fun _ => by rw [Nat.add_sub_cancel];exact g,fun _ => h⟩
    · by_cases d : Matched j i
      · exact Or.inl ⟨i,d,g,k⟩
      · unfold Matched at d
        exact Or.inl ⟨i+1,by omega,k,h⟩

theorem Trap.start {l r : Nat} {P : Game} (H : Trap l r P) (u : l≤r) :
    ¬P empty := by
  intro p
  have e := H l (Nat.le_refl _) u empty p
  simp [Paired,empty] at e

theorem Trap.restrict {l r a b x y : Nat} {P : Game} (H : Trap l r P)
    (u : l≤a) (v : b≤r)
    (g : ∀ j, a≤j → j≤b → Reply j x y ∧ 2*j≠x ∧
        (a<j → 2*j-1≠x) ∧ (j<b → 2*j+1≠x)) :
    Trap a b (turn P x y) := by
  intro j s t z h
  obtain ⟨d,w,i,k⟩ := g j s t
  rcases H j (by omega) (by omega) (play x y z) h with p | ⟨p,q,f⟩
  · exact Or.inl (pairStep d z p)
  · exact Or.inr ⟨old w p,fun n => old (i n) (q (by omega)),fun n => old (k n) (f (by omega))⟩

theorem Trap.hit {l r j : Nat} {P : Game} (H : Trap l r P)
    (u : l≤j) (v : j≤r) (d : l<r) :
    ∃ y, Under (turn P (2*j) y) (Paired j) := by
  have a : ∀ y, Reply j (2*j) y := by
    intro y i h
    unfold Matched at h
    omega
  by_cases h : j<r
  · refine ⟨2*j+1,?_⟩
    intro z f
    rcases H j u v _ f with p|p
    · exact pairStep (a _) z p
    · exact False.elim (stop rfl (by omega) (p.2.2 h))
  · refine ⟨2*j-1,?_⟩
    intro z f
    rcases H j u v _ f with p|p
    · exact pairStep (a _) z p
    · exact False.elim (stop rfl (by omega) (p.2.1 (by omega)))

/-- One step either closes the gap with a fixed matching, or keeps
    at least the larger half of the consecutive candidate indices. -/
theorem Trap.move {l r x d : Nat} {P : Game} (H : Trap l r P)
    (n : l<r) (size : l+2*d≤r) :
    (∃ y j, Under (turn P x y) (Paired j)) ∨
    ∃ y a b, a+d≤b ∧ Trap a b (turn P x y) := by
  by_cases even : x%2=0
  · by_cases lo : x<2*l
    · refine Or.inr ⟨x+1,l,r,by omega,H.restrict (by omega) (by omega) ?_⟩
      intro j s t
      refine ⟨?_,by omega,by omega,by omega⟩
      intro i h
      unfold Matched at h
      omega
    by_cases hi : 2*r<x
    · refine Or.inr ⟨x-1,l,r,by omega,H.restrict (by omega) (by omega) ?_⟩
      intro j s t
      refine ⟨?_,by omega,by omega,by omega⟩
      intro i h
      unfold Matched at h
      omega
    obtain ⟨y,p⟩ := H.hit (j:=x/2) (by omega) (by omega) n
    rw [show 2*(x/2)=x by omega] at p
    exact Or.inl ⟨y,x/2,p⟩
  · by_cases lft : l+d≤x/2
    · refine Or.inr ⟨x+1,l,min r (x/2),by omega,H.restrict (by omega) (by omega) ?_⟩
      intro j s t
      refine ⟨?_,by omega,by omega,by omega⟩
      intro i h
      unfold Matched at h
      omega
    · refine Or.inr ⟨x-1,max l (x/2+1),r,by omega,H.restrict (by omega) (by omega) ?_⟩
      intro j s t
      refine ⟨?_,by omega,by omega,by omega⟩
      intro i h
      unfold Matched at h
      omega

def width : Nat → Nat
 | 0 => 0
 | t+1 => 2^t

theorem Trap.lower {l r t : Nat} {P : Game} (H : Trap l r P)
    (n : l+width t≤r) : ¬Can t P := by
  induction t generalizing l r P with
  | zero =>
    simp only [width] at n
    exact H.start (by omega)
  | succ t ih =>
    rw [width] at n
    have g : 0 < 2^t := Nat.pow_pos (by decide)
    have b : l+2*(width t)≤r := by
      cases t with
      | zero => simp [width];omega
      | succ u => rw [width];rw [Nat.pow_succ] at n;omega
    rw [Can]
    rintro (p | ⟨x,p⟩)
    · exact H.start (by omega) p
    · rcases H.move (x:=x) (by omega) b with ⟨y,j,c⟩|⟨y,a,v,u,w⟩
      · exact noPair j t (weaken c (p y))
      · exact ih w u (p y)

/-- The exact deadline counts Black moves, including the final move. -/
theorem exactTime (m t : Nat) :
    Can (t+1) (Full 0 (0+2*m)) ↔ m < 2^t := by
  constructor
  · intro p
    by_cases q : m<2^t
    · exact q
    · exact False.elim ((beginTrap m).lower (t:=t+1) (by rw [width];omega) p)
  · exact attack

#print axioms noPair
#print axioms exactTime
end Signal

