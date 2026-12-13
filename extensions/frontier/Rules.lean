import Init

/- Finite residual Maker–Breaker games. Bits are indexed from 0.
   Each mask gives all still empty sites of a target not yet met by White.
   A missing label acts as a pass. The zero mask is a completed target.
   The use of arbitrary natural labels avoids an artificial board edge. -/
namespace Outside
abbrev Goals := List Nat

def dec (e b : Nat) := e &&& (e ^^^ 2^b)
def turn (F : Goals) (b w : Nat) : Goals :=
  (F.filter fun e => !(e.testBit w)).map (fun e => dec e b)

theorem mem_turn {F : Goals} {b w q : Nat} :
    q ∈ turn F b w ↔ ∃ e ∈ F, e.testBit w = false ∧ dec e b = q := by
  simp only [turn, List.mem_map, List.mem_filter, Bool.not_eq_true', and_assoc]

theorem mem_dec (e b j : Nat) :
    (dec e b).testBit j = true ↔ e.testBit j = true ∧ b ≠ j := by
  by_cases h : b = j <;> cases h' : e.testBit j <;>
    simp [dec, h, h']

def Sub (a b : Nat) := ∀ j, a.testBit j = true → b.testBit j = true
theorem sub_refl (a : Nat) : Sub a a := fun _ h => h

theorem sub_and {a b : Nat} (h : a &&& b = a) : Sub a b := by
  intro j hx
  have u := congrArg (fun z => Nat.testBit z j) h
  simp [hx] at u
  exact u

theorem sub_zero {a : Nat} (h : Sub a 0) : a = 0 := by
  refine Nat.eq_of_testBit_eq (fun j => ?_)
  cases he : a.testBit j with
  | true => exact (h j he).symm
  | false => simp

theorem sub_dec {a b : Nat} (h : Sub a b) (i : Nat) :
    Sub (dec a i) (dec b i) := by
  intro j hj
  obtain ⟨v,w⟩ := (mem_dec _ _ _).mp hj
  exact (mem_dec _ _ _).mpr ⟨h j v,w⟩

def Covers (F G : Goals) := ∀ e ∈ F, ∃ t ∈ G, Sub t e
theorem selfcover (F : Goals) : Covers F F := fun e h => ⟨e,h,sub_refl e⟩

theorem cov_turn {F G : Goals} (m : Covers F G) (b w : Nat) :
    Covers (turn F b w) (turn G b w) := by
  intro e h
  obtain ⟨q,r,s,rfl⟩ := mem_turn.mp h
  obtain ⟨t,ht,le⟩ := m q r
  have hw : t.testBit w = false := by
    cases h : t.testBit w
    · rfl
    · exact Bool.noConfusion ((le w h).symm.trans s)
  exact ⟨_,mem_turn.mpr ⟨t,ht,hw,rfl⟩,sub_dec le b⟩

def checkCover (F G : Goals) : Bool :=
  F.all fun e => G.any fun t => t &&& e == t

theorem covers {F G : Goals} (h : checkCover F G = true) : Covers F G := by
  intro e v
  obtain ⟨t,u,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp h e v)
  exact ⟨t,u,sub_and (beq_iff_eq.mp r)⟩

structure Invariant (I : Goals → Prop) : Prop where
  alive : ∀ F, I F → 0 ∉ F
  step : ∀ F, I F → ∀ b : Nat, ∃ w, b ≠ w ∧ I (turn F b w)

def Safe (F : Goals) := ∃ I, Invariant I ∧ I F

theorem Safe.alive {F : Goals} (h : Safe F) : 0 ∉ F := by
  obtain ⟨_,i,t⟩ := h
  exact i.alive _ t

theorem Safe.step {F : Goals} (h : Safe F) (b : Nat) :
    ∃ w, b ≠ w ∧ Safe (turn F b w) := by
  obtain ⟨I,i,t⟩ := h
  obtain ⟨w,s,g⟩ := i.step _ t b
  exact ⟨w,s,I,i,g⟩

theorem Safe.weaken {F G : Goals} (h : Safe G) (m : Covers F G) : Safe F := by
  let J := fun A => ∃ B, Safe B ∧ Covers A B
  refine ⟨J,?_,G,h,m⟩
  constructor
  · rintro A ⟨B,ok,r⟩ e
    obtain ⟨u,v,t⟩ := r 0 e
    exact ok.alive (sub_zero t ▸ v)
  · rintro A ⟨B,ok,r⟩ b
    obtain ⟨w,n,t⟩ := ok.step b
    exact ⟨w,n,_,t,cov_turn r b w⟩

def On (F : Goals) (b : Nat) := ∃ e ∈ F, e.testBit b = true

theorem small {F : Goals} {n b : Nat}
    (h : ∀ e ∈ F, e < 2 ^ n) (p : On F b) : b < n := by
  obtain ⟨e,hx,v⟩ := p
  apply Nat.lt_of_not_le
  intro z
  have k := Nat.pow_le_pow_right (n:=2) (by decide) z
  exact Bool.noConfusion (v.symm.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h e hx) k)))

theorem exists_not_mem_pair (F : Goals) (b : Nat) : ∃ j, ¬ On F j ∧ b ≠ j := by
  have a : ∃ n : Nat, ∀ e ∈ F, e < 2 ^ n := by
    induction F with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨x+n, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | u
      · exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.lt_of_lt_of_le (h e u) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨n,u⟩ := a
  refine ⟨n+b+1,fun c => ?_,by omega⟩
  have := small u c
  omega

theorem inactive {F : Goals} {b w : Nat} (h : ¬On F b) (r : ¬On F w) :
    turn F b w = F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    have u : e.testBit b = false := by
      cases z : e.testBit b
      · rfl
      · exact False.elim (h ⟨_,by simp,z⟩)
    have v : e.testBit w = false := by
      cases z : e.testBit w
      · rfl
      · exact False.elim (r ⟨_,by simp,z⟩)
    have hx : dec e b = e := by
      refine Nat.eq_of_testBit_eq (fun i => ?_)
      by_cases t : b=i
      · subst i; simp [dec,u]
      · simp [dec,t]
    have a : turn es b w = es := by
      apply ih
      · rintro ⟨y,m,o⟩; exact h ⟨y,by simp [m],o⟩
      · rintro ⟨y,m,o⟩; exact r ⟨y,by simp [m],o⟩
    simp only [turn] at a ⊢
    simp [v,hx,a]

theorem play {F : Goals} (h : 0 ∉ F)
    (d : ∀ b, On F b → ∃ w, b ≠ w ∧ Safe (turn F b w)) : Safe F := by
  let J := fun G => G = F ∨ Safe G
  refine ⟨J,?_,Or.inl rfl⟩
  constructor
  · rintro G (rfl | t)
    · exact h
    · exact t.alive
  · rintro G (rfl | t) b
    · by_cases b0 : On G b
      · obtain ⟨w,n,v⟩ := d b b0
        exact ⟨w,n,Or.inr v⟩
      · obtain ⟨j,r,s⟩ := exists_not_mem_pair G b
        exact ⟨j,s,Or.inl (inactive b0 r)⟩
    · obtain ⟨w,n,v⟩ := t.step b
      exact ⟨w,n,Or.inr v⟩
end Outside

