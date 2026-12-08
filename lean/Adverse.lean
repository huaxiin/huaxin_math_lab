import LinksLower

namespace SevenAdverse
open SevenUpper SevenHall

/-- Pairing may leave any unneeded free cells unused. -/
def PartialStops (h : Nat) : Nat → Nat → Nat → Prop
  | 0, m, b => PartialCover h m b
  | k+1, m, b => PartialCover h m b ∨
    ∀ p : Fin (4*h), free m b p = true →
      won h (addStone m p) = false ∧ ∃ q : Fin (4*h),
        free (addStone m p) b q = true ∧ PartialStops h k (addStone m p) (addStone b q)

theorem stops_partial {h k m b} (c : StopsIn h k m b) : PartialStops h k m b := by
  induction k generalizing m b with
  | zero => exact pairCover_partial c
  | succ k ih =>
    rcases c with now | later
    · exact Or.inl (pairCover_partial now)
    · right
      intro p hp
      obtain ⟨noWin, q,hq,child⟩ := later p hp
      exact ⟨noWin,q,hq,ih child⟩

def getByte (data : ByteArray) (pos : Nat) : Nat := (data[pos]?.getD 0).toNat
def ptr (data : ByteArray) (pos : Nat) : Nat :=
  getByte data pos - 33 + 90 * (getByte data (pos+1)-33) +
    8100 * (getByte data (pos+2)-33)

/-- Data select only the Maker move and offsets. Every legal Breaker reply
    is checked. The stopping test may depend on an untrusted offset. -/
def check (n : Nat) (es : List Nat) (data : ByteArray)
    (can : Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | 0, off, m, b => !can off m b
  | k+1, off, m, b =>
    !can off m b &&
    let raw := getByte data off
    let p := raw-33
    raw >= 33 && p < n && free m b p &&
    let after := addStone m p
    (es.any fun e => after &&& e == e) ||
    (List.range n).all fun q =>
      !(free after b q) ||
      check n es data can k (ptr data (off+1+3*q)) after (addStone b q)

theorem replay_sound {h : Nat} (data : ByteArray) (can : Nat → Nat → Nat → Bool)
    (necessary : ∀ off m b, PartialCover h m b → can off m b = true)
    (k off m b : Nat) (ok : check (4*h) (goals h) data can k off m b = true) :
    ¬ PartialStops h k m b := by
  induction k generalizing off m b with
  | zero =>
    simp only [check, Bool.not_eq_true'] at ok
    intro c
    exact Bool.noConfusion (ok.symm.trans (necessary off m b c))
  | succ k ih =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.or_eq_true] at ok
    obtain ⟨hn, ⟨⟨_,hp⟩,hf⟩, continuation⟩ := ok
    intro win
    rcases win with now | later
    · exact Bool.noConfusion (hn.symm.trans (necessary off m b now))
    · let p : Fin (4*h) := ⟨_,hp⟩
      have step := later p hf
      rcases continuation with immediate | subtree
      · exact Bool.noConfusion ((show won h _ = true from immediate).symm.trans step.1)
      · obtain ⟨q,hq,hchild⟩ := step.2
        have yes := List.all_eq_true.mp subtree q.val (List.mem_range.mpr q.isLt)
        dsimp [p] at hq
        simp only [hq, Bool.not_true, Bool.false_or] at yes
        exact ih _ _ _ yes hchild

end SevenAdverse
