import UpperDefs
import PairGame

namespace StripBridge
open SevenUpper StripPair

def history {n : Nat} : List (Fin n) → Nat
  | [] => 0
  | p::ps => addStone (history ps) p.val

theorem history_bit {n : Nat} (ps : List (Fin n)) (i : Nat) :
    (history ps).testBit i = true ↔ ∃ p ∈ ps, p.val = i := by
  induction ps with
  | nil => simp [history]
  | cons p rest ih =>
    simp only [history, addStone, Nat.testBit_or, Bool.or_eq_true,
      cellBit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨q, hq, rfl⟩ | rfl)
      · exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · exact ⟨p, List.mem_cons_self .., rfl⟩
    · rintro ⟨q,hq,rfl⟩
      rcases List.mem_cons.mp hq with rfl | h
      · exact Or.inr rfl
      · exact Or.inl ⟨q,h,rfl⟩

theorem at_fin {n : Nat} (ps : List (Fin n)) (p : Fin n) :
    (history ps).testBit p.val = true ↔ p ∈ ps := by
  rw [history_bit]
  constructor
  · rintro ⟨q,hq,he⟩
    exact Fin.ext he ▸ hq
  · intro hp; exact ⟨p,hp,rfl⟩

theorem and_zero (x y : Nat) :
    x &&& y = 0 ↔ ∀ i, x.testBit i = true → y.testBit i ≠ true := by
  constructor
  · intro h i hx hy
    have hh := congrArg (fun z : Nat => z.testBit i) h
    simp [hx,hy] at hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

theorem bitand_cell {x i : Nat} : x &&& cellBit i ≠ 0 ↔ x.testBit i = true := by
  change (¬x &&& cellBit i = 0) ↔ _
  rw [and_zero]
  simp only [cellBit, Nat.one_shiftLeft, Nat.testBit_two_pow]
  constructor
  · intro h
    cases he : x.testBit i with
    | true => rfl
    | false =>
      exfalso
      apply h
      intro j hj hij
      have eq : i = j := of_decide_eq_true hij
      subst j
      simp [he] at hj
  · intro hi h; exact h i hi (by simp)

theorem free_iff {n : Nat} (M B : List (Fin n)) (p : Fin n) :
    free (history M) (history B) p = true ↔ Free M B p := by
  unfold free Free
  simp only [beq_iff_eq]
  have hn := @bitand_cell (history M ||| history B) p.val
  rw [Nat.testBit_or, Bool.or_eq_true, at_fin, at_fin] at hn
  grind

theorem clean_and_zero {n : Nat} {e B : List (Fin n)}
    (ha : ∀ t ∈ e, t ∉ B) : history B &&& history e = 0 := by
  apply (and_zero ..).mpr
  intro i hb he
  obtain ⟨p,hp,rfl⟩ := (history_bit B i).mp hb
  exact ha p ((at_fin e p).mp he) hp

theorem contained_mask {n : Nat} {e M : List (Fin n)}
    (incl : ∀ p ∈ e, p ∈ M) : history M &&& history e = history e := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : (history e).testBit i with
  | false => simp [h]
  | true =>
    obtain ⟨p,hp,rfl⟩ := (history_bit e i).mp h
    simp [h, (at_fin M p).mpr (incl p hp)]

variable {h : Nat} {E : List (List (Fin (4*h)))}
def Included (h : Nat) (E : List (List (Fin (4*h)))) : Prop :=
  ∀ e ∈ E, history e ∈ goals h

theorem geometric_win (subset : Included h E) (M : List (Fin (4*h))) :
    Wins E M → won h (history M) = true := by
  rintro ⟨e,he,hm⟩
  exact List.any_eq_true.mpr ⟨_,subset e he,by simp [contained_mask hm]⟩

theorem cover_translates (subset : Included h E) (M B : List (Fin (4*h)))
    (cover : PairCover h (history M) (history B)) : Paired E M B := by
  obtain ⟨f, mate, covers⟩ := cover
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    obtain ⟨hf, hd, hb⟩ := mate p ((free_iff M B p).mpr hp)
    exact ⟨(free_iff M B _).mp hf, hd, hb⟩
  · intro e he alive
    obtain ⟨p, hp, hp1, hp2⟩ := covers _ (subset e he) (clean_and_zero alive)
    exact ⟨p, (free_iff M B _).mp hp, (at_fin e p).mp (bitand_cell.mp hp1),
      (at_fin e (f p)).mp (bitand_cell.mp hp2)⟩

/-! This invariant separates the explicit strategy prefix from indefinite
    paired play. Separate is necessary when checking a Maker win before reply. -/
def Invariant (h : Nat) (E : List (List (Fin (4*h)))) (M B : List (Fin (4*h))) : Prop :=
  Separate M B ∧ ((∃ k, StopsIn h k (history M) (history B)) ∨ Paired E M B)

theorem invariant_step (subset : Included h E) {M B : List (Fin (4*h))}
    (hi : Invariant h E M B) (p : Fin (4*h)) (hp : Free M B p) :
    ¬Wins E (p::M) ∧ ∃ q, Free (p::M) B q ∧ Invariant h E (p::M) (q::B) := by
  obtain ⟨hs, hs'⟩ := hi
  have late (c : Paired E M B) :
      ¬Wins E (p::M) ∧ ∃ q, Free (p::M) B q ∧ Invariant h E (p::M) (q::B) := by
    obtain ⟨safe,q,hq,next⟩ := paired_step hs c p hp
    exact ⟨safe,q,hq,separate_move hs hp hq,Or.inr next⟩
  rcases hs' with ⟨k,hk⟩ | hc
  · cases k with
    | zero => exact late (cover_translates subset M B hk)
    | succ k =>
      rcases hk with cover | next
      · exact late (cover_translates subset M B cover)
      · obtain ⟨safe,q,hq,child⟩ := next p ((free_iff M B p).mpr hp)
        have hq' := (free_iff (p::M) B q).mp hq
        refine ⟨?_,q,hq',separate_move hs hp hq',Or.inl ⟨k,child⟩⟩
        intro wonNow
        have bad := geometric_win subset (p::M) wonNow
        change won h (addStone (history M) p.val) = true at bad
        simp [safe] at bad
  · exact late hc

end StripBridge
