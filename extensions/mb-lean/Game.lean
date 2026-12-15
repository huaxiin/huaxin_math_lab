module
@[expose] public section

/-! # Residual Maker–Breaker games

Cell numbers are natural numbers. A target is the bit mask of the cells
Black still has to take. White deletes every target it meets. Thus playing
outside the live cells, or on a spent cell in this representation, is a
pass. A White reply must differ from the current Black move. No inference
ever substitutes a value obtained by a search program for a proof.
-/
namespace Contacts

abbrev Game := List Nat

def bit (i : Nat) : Nat := 1 <<< i
abbrev Has (e i : Nat) : Prop := e.testBit i = true
def Sub (a b : Nat) : Prop := ∀ i, Has a i → Has b i
def Refines (g h : Game) : Prop := ∀ e ∈ h, ∃ d ∈ g, Sub d e
def support : Game → Nat
  | [] => 0
  | e :: es => e ||| support es

def cut (b e : Nat) := e ^^^ (e &&& bit b)
def takeB (g : Game) (b : Nat) : Game := g.map (cut b)
def takeW (g : Game) (w : Nat) : Game := g.filter fun e => !e.testBit w
def turn (g : Game) (b w : Nat) : Game := takeW (takeB g b) w

/-- The board must be safe now and after each of the next k Black moves.
An empty target survives every filter, including the immediate White reply. -/
def Hold : Nat → Game → Prop
  | 0, g => 0 ∉ g
  | k+1, g => 0 ∉ g ∧ ∀ b, ∃ w, w ≠ b ∧ Hold k (turn g b w)

def Safe (g : Game) := ∀ k, Hold k g
def Attack (k : Nat) (g : Game) := ¬ Hold k g

@[simp] theorem has_bit {i j} : Has (bit i) j ↔ i = j := by
  simp [Has, bit, Nat.one_shiftLeft, Nat.testBit_two_pow]

@[simp] theorem not_has_zero {i} : ¬ Has 0 i := by simp [Has]

@[simp] theorem has_or {a b i} : Has (a ||| b) i ↔ Has a i ∨ Has b i := by
  simp [Has]
@[simp] theorem has_and {a b i} : Has (a &&& b) i ↔ Has a i ∧ Has b i := by
  simp [Has]

theorem subset_iff {a b : Nat} : a &&& b = a ↔ Sub a b := by
  constructor
  · intro h i ha
    exact (has_and.mp (show Has (a &&& b) i from h.symm ▸ ha)).2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases ha : Has a i
    · simp [ha, h i ha, Has] at *
    · simp [Has] at ha
      simp [ha]

theorem sub_refl (e : Nat) : Sub e e := fun _ h => h
theorem sub_trans {a b c : Nat} (s : Sub a b) (t : Sub b c) : Sub a c :=
  fun i h => t i (s i h)
theorem sub_zero {e : Nat} (s : Sub e 0) : e = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_testBit s)

theorem refine_refl (g : Game) : Refines g g := fun e he => ⟨e,he,sub_refl _⟩
theorem refine_trans {g h k : Game} (s : Refines g h) (t : Refines h k) : Refines g k := by
  intro e he
  obtain ⟨d,hd,r⟩ := t e he
  obtain ⟨a,ha,q⟩ := s d hd
  exact ⟨a,ha,sub_trans q r⟩

@[simp] theorem has_cut {e b i} : Has (cut b e) i ↔ Has e i ∧ i ≠ b := by
  by_cases h : i = b
  · subst i
    simp [Has,cut,bit,Nat.one_shiftLeft]
  · simp [Has,cut,bit,Nat.one_shiftLeft, Ne.symm h,h]

@[simp] theorem cut_zero (b) : cut b 0 = 0 := by simp [cut]
@[simp] theorem mem_B {e g b} : e ∈ takeB g b ↔ ∃ d ∈ g, cut b d = e :=
  List.mem_map
@[simp] theorem mem_W {e g w} : e ∈ takeW g w ↔ e ∈ g ∧ ¬Has e w := by
  simp [takeW, Has]
theorem mem_turn {e g b w} (h : w ≠ b) :
    e ∈ turn g b w ↔ ∃ d ∈ g, ¬Has d w ∧ cut b d = e := by
  simp only [turn, mem_W, mem_B]
  constructor
  · rintro ⟨⟨d,hd,rfl⟩,h'⟩
    exact ⟨d,hd,fun a => h' (has_cut.mpr ⟨a,h⟩),rfl⟩
  · rintro ⟨d,hd,r,rfl⟩
    exact ⟨⟨d,hd,rfl⟩,fun a => r (has_cut.mp a).1⟩

@[simp] theorem has_support {g : Game} {i} : Has (support g) i ↔ ∃ e ∈ g, Has e i := by
  induction g with
  | nil => simp [support]
  | cons a l ih => simp [support,ih]

theorem refB {g h : Game} (r : Refines g h) (b) : Refines (takeB g b) (takeB h b) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_B.mp he
  obtain ⟨f,hf,s⟩ := r d hd
  exact ⟨cut b f,mem_B.mpr ⟨f,hf,rfl⟩,fun i ha =>
    has_cut.mpr ⟨s i (has_cut.mp ha).1, (has_cut.mp ha).2⟩⟩
theorem refW {g h : Game} (r : Refines g h) (w) : Refines (takeW g w) (takeW h w) := by
  intro e he
  obtain ⟨d,hd,s⟩ := r e (mem_W.mp he).1
  exact ⟨d,mem_W.mpr ⟨hd,fun h => (mem_W.mp he).2 (s w h)⟩,s⟩

theorem hold_mono {k : Nat} {g h : Game} (r : Refines g h) (s : Hold k g) : Hold k h := by
  have base : 0 ∉ g → 0 ∉ h := by
    intro x y
    obtain ⟨d,hd,p⟩ := r 0 y
    exact x (sub_zero p ▸ hd)
  induction k generalizing g h with
  | zero => exact base s
  | succ k ih =>
    rw [Hold] at s ⊢
    refine ⟨base s.1,fun b => ?_⟩
    obtain ⟨w,hw,t⟩ := s.2 b
    exact ⟨w,hw,ih (refW (refB r b) w) t (by
      intro x y
      obtain ⟨d,hd,p⟩ := refW (refB r b) w 0 y
      exact x (sub_zero p ▸ hd))⟩

theorem safe_mono {g h : Game} (r : Refines g h) (s : Safe g) : Safe h :=
  fun k => hold_mono r (s k)
theorem hold_now {k g} (s : Hold k g) : 0 ∉ g := by
  cases k with
  | zero => exact s
  | succ k => exact s.1
theorem hold_down {k g} (s : Hold (k+1) g) : Hold k g := by
  induction k generalizing g with
  | zero => exact s.1
  | succ k ih =>
    refine ⟨s.1,fun b => ?_⟩
    obtain ⟨w,h,t⟩ := s.2 b
    exact ⟨w,h,ih t⟩
theorem hold_le {j k g} (h : j ≤ k) (s : Hold k g) : Hold j g := by
  induction h with
  | refl => exact s
  | step _ ih => exact ih (hold_down s)
theorem empty_safe : Safe [] := by
  intro k
  induction k with
  | zero => exact List.not_mem_nil
  | succ k ih => exact ⟨List.not_mem_nil,fun b => ⟨b+1,Nat.succ_ne_self b,ih⟩⟩

theorem pass_w {g : Game} {w} (e : ¬Has (support g) w) : takeW g w = g := by
  apply List.filter_eq_self.mpr
  intro z hz
  have h : ¬Has z w := fun p => e (has_support.mpr ⟨z,hz,p⟩)
  simpa [Has] using h

theorem pass_b {g : Game} {b} (e : ¬Has (support g) b) : takeB g b = g := by
  refine (List.map_congr_left (g := id) (l := g) (f := cut b) ?_).trans (List.map_id _)
  intro z hz
  have h : ¬Has z b := fun p => e (has_support.mpr ⟨z,hz,p⟩)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases v : i=b
  · subst i
    simp [Has] at h
    simp [cut,h]
  · simp [cut, bit, Nat.one_shiftLeft,Ne.symm v]

/-- A finite horizon for every k suffices for an actual reply, since there
are only finitely many live replies and one extra pass class. -/
theorem uniform_reply {g : Game} (s : Safe g) (b : Nat) :
    ∃ w, w ≠ b ∧ Safe (turn g b w) := by
  classical
  let p := support (takeB g b) + b + 1
  have bp : p ≠ b := by unfold p; omega
  have bound : ∀ {x}, p ≤ x → ¬ Has (support (takeB g b)) x := by
    intro x hx ht
    have := Nat.ge_two_pow_of_testBit ht
    have := Nat.lt_two_pow_self (n:=x)
    unfold p at hx
    omega
  have aux : ∀ l : List Nat, (∀ k, ∃ w ∈ l, w ≠ b ∧ Hold k (turn g b w)) →
      ∃ w, w ≠ b ∧ Safe (turn g b w) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro t
      by_cases ha : a ≠ b ∧ Safe (turn g b a)
      · exact ⟨a,ha⟩
      · have hk : ∃ k, ¬ (a ≠ b ∧ Hold k (turn g b a)) := by
          apply Classical.byContradiction
          intro h
          have all : ∀ k, a ≠ b ∧ Hold k (turn g b a) :=
            fun k => Classical.byContradiction fun n => h ⟨k,n⟩
          exact ha ⟨(all 0).1,fun k => (all k).2⟩
        obtain ⟨k,hk⟩ := hk
        apply ih
        intro j
        obtain ⟨w,hw,n,t'⟩ := t (k+j)
        rcases List.mem_cons.mp hw with hw|hw
        · subst w; exact False.elim (hk ⟨n,hold_le (by omega) t'⟩)
        · exact ⟨w,hw,n,hold_le (by omega) t'⟩
  apply aux (List.range (p+1))
  intro k
  obtain ⟨w,n,h⟩ := (s (k+1)).2 b
  by_cases hw : w < p
  · exact ⟨w,List.mem_range.mpr (by omega),n,h⟩
  · refine ⟨p,List.mem_range.mpr (by omega),bp,?_⟩
    rw [turn,pass_w (bound (Nat.le_refl _))]
    rw [turn,pass_w (bound (Nat.le_of_not_lt hw))] at h
    exact h
end Contacts
