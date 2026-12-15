module
public import Patch

@[expose] public section

/-! # Checking a post-ordered White decision graph

Each table entry is only a pair of masks. EMPTY, the sentinel for an
invalid reference, can do nothing except help with an actual pairing.
Neither later entries nor entries from other games can be read. -/
namespace Contacts.White
abbrev DB := Array (Nat × Nat)
def lookup (base : Game) (a : DB) (k : Nat) : Game :=
  let p := (a[k]?).getD (0,0)
  restrictG base p.1 p.2

def Valid (base : Game) (a : DB) : Prop := ∀ p ∈ a, Safe (restrictG base p.1 p.2)
theorem at_safe {base a} (v : Valid base a) (k : Nat) : Safe (lookup base a k) := by
  unfold lookup
  by_cases h : k < a.size
  · rw [Array.getElem?_eq_getElem h]
    exact v _ (Array.getElem_mem h)
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    cases base <;> exact empty_safe

/-- An uncovered bit of the result would mean that no verified Black move
dominates that cell. Intersection handles infinitely many outside cells. -/
def replies (d : ByteArray) (base : Game) (a : DB) (g : Game) :
    Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | n+1,i =>
    let b := oct d i
    let w := oct d (i+1)
    let (k,j) := num d (i+2)
    if w == b then none else
    match complete d (turn g b w) (lookup base a k) j with
    | none => none
    | some u =>
      let left := support (takeW g b)
      if n == 0 then some (left,u)
      else match replies d base a g n u with
        | none => none
        | some (m,t) => some (m &&& left,t)

theorem replies_sound {d base a g n i u m} (v : Valid base a)
    (h : replies d base a g n i = some (m,u)) :
    ∀ x, ¬ Has m x → Answer g x := by
  induction n generalizing i u m with
  | zero => contradiction
  | succ n ih =>
    rw [replies] at h
    dsimp only at h
    split at h
    next => contradiction
    next neq =>
      split at h
      next => contradiction
      next k hk =>
        have ans : Answer g (oct d i) :=
          ⟨oct d (i+1),by simpa using neq,complete_safe hk (at_safe v _)⟩
        have localAns : ∀ x, ¬ Has (support (takeW g (oct d i))) x → Answer g x := by
          intro x hp
          apply weaker ans
          intro e he he'
          apply Classical.byContradiction
          intro ne
          exact hp (has_support.mpr ⟨e,mem_W.mpr ⟨he,ne⟩,he'⟩)
        split at h
        next => cases h; exact localAns
        next =>
          split at h
          next => contradiction
          next m' i' e =>
            cases h
            intro x hx
            by_cases p : Has m' x
            · exact localAns x (fun q => hx (has_and.mpr ⟨p,q⟩))
            · exact ih e x p

def run (d : ByteArray) (base : Game) : Nat → Nat → DB → Option (DB × Nat)
  | 0, i, a => some (a,i)
  | n+1,i,a =>
    let (m,i) := num d i
    let (f,i) := num d i
    let (c,i) := num d i
    match replies d base a (restrictG base m f) c i with
    | some (0,j) => run d base n j (a.push (m,f))
    | _ => none

theorem run_sound {d base n i a c j} (v : Valid base a)
    (h : run d base n i a = some (c,j)) : Valid base c := by
  induction n generalizing a i with
  | zero => cases h; exact v
  | succ n ih =>
    rw [run] at h
    dsimp only at h
    split at h
    next u q =>
      refine ih ?_ h
      intro t ht
      rcases Array.mem_push.mp ht with h|rfl
      · exact v _ h
      · exact from_answers (fun x => replies_sound v q x not_has_zero)
    next => contradiction

def finish (d : ByteArray) (base g : Game) (a : DB) (i : Nat) :=
  let (k,j) := num d i
  fits base g && complete d base.reverse (lookup base a k) j == some d.size

def check (d : ByteArray) (g : Game) : Bool :=
  let (n,i) := num d 0
  let (base,i) := collect d n i []
  let (m,i) := num d i
  match run d base m i #[(0,0)] with
  | none => false
  | some (a,j) => finish d base g a j

theorem check_sound {d g} (h : check d g = true) : Safe g := by
  unfold check at h
  dsimp only at h
  split at h
  next => contradiction
  next a j r =>
    have iv := run_sound (by
      intro t ht
      simp at ht
      subst t
      generalize collect d (num d 0).1 (num d 0).2 [] = z
      rcases z with ⟨_|_,_⟩ <;> exact empty_safe) r
    unfold finish at h
    dsimp only at h
    obtain ⟨hg,hp⟩ := Bool.and_eq_true_iff.mp h
    apply safe_mono _ (complete_safe (eq_of_beq hp) (at_safe iv _))
    intro e he
    obtain ⟨t,ht,hq⟩ := fits_iff.mp hg e he
    exact ⟨t,List.mem_reverse.mpr ht,hq⟩

#print axioms check_sound
end Contacts.White
