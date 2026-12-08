import UpperDefs
import Std

namespace SevenUpper

def read (d : ByteArray) (i : Nat) : Nat := (d[i]?.getD 0).toNat - 33
def ptr (d : ByteArray) (i : Nat) : Nat :=
  read d i + 64*(read d (i+1) + 64*(read d (i+2) + 64*(read d (i+3) + 64*read d (i+4))))
def reflect (h s p : Nat) : Nat :=
  let x := p % 4
  let y := p / 4
  (if s % 2 = 1 then 3-x else x) + 4*(if s / 2 = 1 then h-1-y else y)

def mate (d : ByteArray) (h s addr : Nat) (p : Fin (4*h)) : Fin (4*h) :=
  let v := reflect h s (read d (addr+1+reflect h s p))
  if hv : v < 4*h then ⟨v,hv⟩ else p

def members (h e : Nat) : List (Fin (4*h)) :=
  (List.finRange (4*h)).filter fun p => e &&& cellBit p != 0

def fields (h : Nat) : List (Nat × List (Fin (4*h))) :=
  (goals h).map fun e => (e, members h e)

def checkPairs (h m b : Nat) (cells : List (Fin (4*h)))
    (fs : List (Nat × List (Fin (4*h)))) (f : Fin (4*h) → Fin (4*h)) : Bool :=
  (cells.all fun p => !free m b p ||
     (free m b (f p) && (f p != p) && (f (f p) == p))) &&
  (fs.all fun (e,ps) => b &&& e != 0 || ps.any fun p =>
      free m b p && e &&& cellBit (f p) != 0)

theorem checkPairs_sound {h m b : Nat} {f}
    (ok : checkPairs h m b (List.finRange (4*h)) (fields h) f = true) :
    PairCover h m b := by
  obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    have h1 := List.all_eq_true.mp hs p (List.mem_finRange p)
    simpa [hp, and_assoc] using h1
  · intro e hem hb
    have hh : (e, members h e) ∈ fields h := List.mem_map.mpr ⟨e,hem,rfl⟩
    have ht := List.all_eq_true.mp he _ hh
    simp only [hb, bne_self_eq_false, Bool.false_or, List.any_eq_true] at ht
    obtain ⟨p,pm,pg⟩ := ht
    have hp := (List.mem_filter.mp pm).2
    refine ⟨p, ?_, ?_, ?_⟩
    · exact (Bool.and_eq_true_iff.mp pg).1
    · simpa using hp
    · simpa using (Bool.and_eq_true_iff.mp pg).2

def check (d : ByteArray) (h s : Nat) (cells : List (Fin (4*h)))
    (fs : List (Nat × List (Fin (4*h)))) (edges : List Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, m,b,a => read d a == 0 && checkPairs h m b cells fs (mate d h s a)
  | k+1, m,b,a =>
    if read d a == 0 then checkPairs h m b cells fs (mate d h s a)
    else cells.all fun p =>
      !free m b p || (Id.run do
        let z := a+1+6*reflect h s p
        let q := reflect h s (read d z)
        let m' := addStone m p
        return !(edges.any fun e => m' &&& e == e) && decide (q < 4*h) && free m' b q &&
          check d h s cells fs edges k m' (addStone b q) (ptr d (z+1)))

theorem check_sound {d h s k m b a}
    (ok : check d h s (List.finRange (4*h)) (fields h) (goals h) k m b a = true) :
    StopsIn h k m b := by
  induction k generalizing m b a with
  | zero => exact checkPairs_sound (Bool.and_eq_true_iff.mp ok).2
  | succ k ih =>
    simp only [check] at ok
    split at ok
    · exact Or.inl (checkPairs_sound ok)
    · right
      intro p hp
      have hv := List.all_eq_true.mp ok p (List.mem_finRange p)
      simp [hp] at hv
      obtain ⟨⟨⟨nw, qlt⟩,qfree⟩, child⟩ := hv
      exact ⟨by simpa [won] using nw, ⟨_,qlt⟩, qfree, ih child⟩

/-- At the root the table gives one row for each actual board coordinate.
    Coordinate transforms never change the game predicate: all moves and
    pair witnesses are checked on the actual board against its original goals. -/
def run (text : String) (h k : Nat) : Bool :=
  let d := text.toUTF8
  let ps := List.finRange (4*h)
  let fs := fields h
  let es := goals h
  ps.all fun p =>
    let s := read d (7*p)
    let q := read d (7*p+1)
    let m := addStone 0 p
    !won h m && decide (q<4*h) && free m 0 q &&
      check d h s ps fs es k m (addStone 0 q) (ptr d (7*p+2))

theorem run_sound {t h k} (ok : run t h k = true) : StopsIn h (k+1) 0 0 := by
  right
  intro p _
  have hv := List.all_eq_true.mp ok p (List.mem_finRange p)
  simp at hv
  obtain ⟨⟨⟨nw, qlt⟩,qfree⟩,child⟩ := hv
  exact ⟨nw, ⟨_,qlt⟩,qfree,check_sound child⟩

end SevenUpper
