import Gap
namespace Signal

def Guards (P : Game) : Prop := ∀ t, ¬Can t P

theorem underPairs {P : Game} {j : Nat} (h : Under P (Paired j)) : Guards P :=
  fun t v => noPair j t (weaken h v)

theorem fromLeft {b j : Nat} {L : Prop} (u : 1≤j) (v : b≤2*j) :
    Under (Path 0 b L False) (Paired j) := by
  intro z h
  unfold Paired Matched
  rcases h with ⟨_,p,q⟩|⟨f,_⟩|⟨i,_,g,p,q,r⟩
  · exact ⟨0,by omega,p,q⟩
  · contradiction
  · by_cases k : i%2=0
    · exact ⟨i,by omega,p,q⟩
    · exact ⟨i+1,by omega,q,r⟩

theorem fromRight {b : Nat} {R : Prop} (g : 2≤b) (h : b%2=0) :
    Under (Path 0 b False R) (Paired 0) := by
  intro z p
  unfold Paired Matched
  rcases p with ⟨f,_⟩|⟨_,p,q⟩|⟨i,_,v,p,q,r⟩
  · contradiction
  · exact ⟨b-1,by omega,p,by rw [Nat.sub_add_cancel (by omega)];exact q⟩
  · by_cases k : i%2=1
    · exact ⟨i,by omega,p,q⟩
    · exact ⟨i+1,by omega,q,r⟩

theorem fork {P : Game} {i j k : Nat} (n : j≠k)
    (a : ∀ z, z i → z j → P z) (b : ∀ z, z i → z k → P z) :
    Can 2 P := by
  apply leading i
  intro w
  by_cases e : j=w
  · exact last (i:=k) (fun z h => b (play i w z) playSelf (keep (by omega) h))
  · exact last (i:=j) (fun z h => a (play i w z) playSelf (keep e h))

/-- Every response away from the two nearest free neighbours loses
    in at most two further Black moves, with no help from an end. -/
theorem nearby {L R : Prop} {b x w : Nat}
    (l : 2≤x) (r : x+2≤b) (p : w≠x-1) (q : w≠x+1) :
    Can 2 (turn (Path 0 b L R) x w) := by
  by_cases k : w=x-2
  · apply fork (i:=x+1) (j:=x-1) (k:=x+2) (by omega)
    · intro z f g
      right;right
      refine ⟨x-1,by omega,by omega,keep (by omega) g,Or.inl (by omega),?_⟩
      rw [show x-1+2=x+1 by omega]
      exact keep (by omega) f
    · intro z f g
      exact Or.inr (Or.inr ⟨x,by omega,r,playSelf,keep (by omega) f,keep (by omega) g⟩)
  · apply fork (i:=x-1) (j:=x+1) (k:=x-2) (by omega)
    · intro z f g
      right;right
      refine ⟨x-1,by omega,by omega,keep (by omega) f,Or.inl (by omega),?_⟩
      rw [show x-1+2=x+1 by omega]
      exact keep (by omega) g
    · intro z f g
      right;right
      refine ⟨x-2,by omega,by omega,keep (by omega) g,?_,Or.inl (by omega)⟩
      rw [show x-2+1=x-1 by omega]
      exact keep (by omega) f

theorem room (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

def leftOnly (m : Nat) := Path 0 (4*m-2) True False
def rightOnly (m : Nat) := Path 0 (4*m-2) False True
def center (m : Nat) := 2*m-1

theorem leftUnique {m w : Nat} (h : 2≤m) :
    Guards (turn (leftOnly m) (center m) w) ↔ w=2*m-2 := by
  unfold leftOnly center
  constructor
  · intro g
    by_cases p : w=2*m-2
    · exact p
    · by_cases q : w=2*m
      · have c := attack (m:=m-1) (t:=m-1) (a:=0) (room _)
        rw [show 0+2*(m-1)=2*m-1-1 by omega] at c
        exact False.elim (g _ (weaken (takeLeft (by omega) (by omega) (by omega)) c))
      · exact False.elim (g 2 (nearby (by omega) (by omega) (by omega) (by omega)))
  · intro e
    have d : Reply (2*m-1) (2*m-1) w := by
      intro i j
      unfold Matched at j
      omega
    apply underPairs (j:=2*m-1)
    exact fun z p => pairStep d z (fromLeft (b:=4*m-2) (L:=True) (by omega) (by omega) _ p)

theorem rightUnique {m w : Nat} (h : 2≤m) :
    Guards (turn (rightOnly m) (center m) w) ↔ w=2*m := by
  unfold rightOnly center
  constructor
  · intro g
    by_cases p : w=2*m
    · exact p
    · by_cases q : w=2*m-2
      · have c := attack (m:=m-1) (t:=m-1) (a:=2*m-1+1) (room _)
        rw [show 2*m-1+1+2*(m-1)=4*m-2 by omega] at c
        exact False.elim (g _ (weaken (takeRight (by omega) (by omega) (by omega)) c))
      · exact False.elim (g 2 (nearby (by omega) (by omega) (by omega) (by omega)))
  · intro e
    have d : Reply 0 (2*m-1) w := by
      intro i j
      unfold Matched at j
      omega
    apply underPairs (j:=0)
    exact fun z p => pairStep d z (fromRight (b:=4*m-2) (R:=True) (by omega) (by omega) _ p)

theorem leftSafe {m : Nat} (h : 2≤m) : Guards (leftOnly m) :=
  underPairs (fromLeft (b:=4*m-2) (j:=2*m-1) (by omega) (by omega))
theorem rightSafe {m : Nat} (h : 2≤m) : Guards (rightOnly m) :=
  underPairs (fromRight (b:=4*m-2) (by omega) (by omega))

#print axioms leftUnique
#print axioms rightUnique
#print axioms leftSafe
#print axioms rightSafe
end Signal

