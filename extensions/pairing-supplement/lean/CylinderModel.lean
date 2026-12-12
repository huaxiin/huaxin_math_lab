import Std
/-!
The 4 by 7 cylinder, rows reduced modulo 7. No external libraries.
Cell (x,y) is numbered x+4*y. Masks use one bit per cell.
-/
namespace CylinderSeven

def cells : List Nat := List.range 28
def cell (x y : Nat) := x + 4*(y%7)
def targets : List (List Nat) :=
  (List.range 7).flatMap (fun y =>
    [(List.range 4).map (fun x => cell x y),
     (List.range 4).map (fun x => cell x (y+x)),
     (List.range 4).map (fun x => cell x (y+7-x))]) ++
  (List.range 4).map (fun x => (List.range 7).map (cell x))

def put (mask i : Nat) : Nat := mask ||| (1 <<< i)
def free (b w : Nat) := cells.filter fun i => !(b ||| w).testBit i
def blackWins (b : Nat) := targets.any (fun row => row.all b.testBit)

-- It suffices to assign two private representatives to each live edge.
-- This explicit geometry test certifies that distinct edges meet at most once.
theorem geometry :
  targets.length = 25 ∧
  (targets.all fun g => g.all fun i => i < 28) = true ∧
  (targets.all fun g => targets.all fun e =>
    g == e || decide ((g.filter fun i => e.contains i).length ≤ 1)) = true ∧
  targets.Nodup ∧ (targets.all (fun g => decide g.Nodup)) = true := by
  native_decide

def live (b w : Nat) :=
  ((targets.filter fun g => !(g.any w.testBit)).map fun g =>
    g.filter fun i => !(b.testBit i)).mergeSort fun g e => decide (g.length ≤ e.length)

def Assign : List (List Nat) → List Nat → Prop
  | [], _ => True
  | g::gs, f => ∃ i ∈ g, i ∈ f ∧ ∃ j ∈ g, i < j ∧ j ∈ f.erase i ∧
      Assign gs ((f.erase i).erase j)

def Pairable (b w : Nat) : Prop := Assign (live b w) (free b w)

def assignB : List (List Nat) → List Nat → Bool
  | [], _ => true
  | g::gs, f => g.any fun i => f.contains i && g.any fun j =>
      decide (i < j) && f.contains j && assignB gs ((f.erase i).erase j)

theorem assign_iff (gs f) : assignB gs f = true ↔ Assign gs f := by
  induction gs generalizing f with
  | nil => simp [assignB, Assign]
  | cons g gs ih =>
    simp only [assignB, Assign, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem,
      decide_eq_true_eq, ih]
    constructor
    · rintro ⟨i, hi, fi, j, hj, ⟨lt, fj⟩, rest⟩
      exact ⟨i, hi, fi, j, hj, lt, (List.mem_erase_of_ne (Nat.ne_of_gt lt)).mpr fj, rest⟩
    · rintro ⟨i, hi, fi, j, hj, lt, fj, rest⟩
      exact ⟨i, hi, fi, j, hj, ⟨lt, List.erase_sublist.subset fj⟩, rest⟩

theorem capacity (gs f) (ok : Assign gs f) : 2*gs.length ≤ f.length := by
  induction gs generalizing f with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨i, _, fi, j, _, _, fj, rest⟩ := ok
    have h := ih _ rest
    have a := List.length_erase_of_mem fi
    have b := List.length_erase_of_mem fj
    have c := List.length_pos_of_mem fj
    simp only [List.length_cons]
    omega

def cover (b w : Nat) : Bool :=
  let f := free b w
  let gs := live b w
  decide (2*gs.length ≤ f.length) && assignB gs f

theorem cover_iff (b w) : cover b w = true ↔ Pairable b w := by
  simp only [cover, Bool.and_eq_true, decide_eq_true_eq, assign_iff, Pairable]
  exact ⟨fun h => h.2, fun ok => ⟨capacity _ _ ok,ok⟩⟩

-- Force k b w means White can force a pairing in at most k more rounds.
def Force : Nat → Nat → Nat → Prop
  | 0, b, w => Pairable b w
  | k+1, b, w => Pairable b w ∨
    (∀ x ∈ free b w, blackWins (put b x) = false ∧
      ∃ y ∈ free (put b x) w, Force k (put b x) (put w y))

theorem step {k b w} (h : Force k b w) : Force (k+1) b w := by
  induction k generalizing b w with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases h with done | play
    · exact Or.inl done
    right
    intro x legal
    obtain ⟨a,y,z,t⟩ := play x legal
    exact ⟨a,y,z,ih t⟩

theorem mono {i k b w} (le : i ≤ k) (h : Force i b w) : Force k b w := by
  induction le with
  | refl => exact h
  | step _ ih => exact step ih

def digit (d : ByteArray) (offset : Nat) : Nat := (d.get! offset).toNat - 33
def ptr (d : ByteArray) (p : Nat) : Nat := digit d p + 90*digit d (p+1)
def upperBytes := (include_str "upper.dat").toUTF8
def lowerBytes := (include_str "lower.dat").toUTF8

-- The change of coordinates selects replies only. Every move and every
-- leaf is checked on the actual 28-cell board, including all first moves.
def norm (o x : Nat) :=
  cell (if o%4 < 2 then x%4 else 3-x%4) (x/4+7-o/4)
def unnorm (o x : Nat) :=
  cell (if o%4 < 2 then x%4 else 3-x%4) (x/4+o/4)
def response (o node x : Nat) : Nat × Nat × Nat :=
  if o == 28 then (cell (3-x%4) (x/4), x, 1+min (x%4) (3-x%4))
  else
    let p := ((node-1)*28+norm o x)*3
    let z := ptr upperBytes p + 8100*digit upperBytes (p+2)
    (unnorm o (z%28),o,z/28)

def verifyUpper : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, b, w, _, _ => cover b w
  | k+1, b, w, o, node =>
    if node == 0 then cover b w
    else (free b w).all fun x =>
      let (y,o',next) := response o node x
      !blackWins (put b x) && (free (put b x) w).contains y &&
        verifyUpper k (put b x) (put w y) o' next

theorem upper_sound (k b w o node) (ok : verifyUpper k b w o node = true) : Force k b w := by
  induction k generalizing b w o node with
  | zero => exact (cover_iff _ _).mp ok
  | succ k ih =>
    rw [verifyUpper] at ok
    split at ok
    · exact Or.inl ((cover_iff _ _).mp ok)
    right
    intro x legal
    have h := List.all_eq_true.mp ok x legal
    generalize response o node x = r at h
    obtain ⟨y,u,v⟩ := r
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
    exact ⟨h.1.1,y,h.1.2,ih _ _ u v h.2⟩

def attack (b w node : Nat) :=
  if node == 0 then
    ((free b w).find? fun x => blackWins (put b x)).getD ((free b w).headD 0)
  else digit lowerBytes ((node-1)*57)

def child (node y : Nat) :=
  if node == 0 then 0 else ptr lowerBytes ((node-1)*57+1+2*y)
def verifyLower : Nat → Nat → Nat → Nat → Bool
  | 0, b, w, _ => !(cover b w)
  | k+1, b, w, node =>
    let x := attack b w node
    !(cover b w) && (free b w).contains x &&
      (blackWins (put b x) || (free (put b x) w).all fun y =>
        verifyLower k (put b x) (put w y) (child node y))

theorem lower_sound (k b w node) (ok : verifyLower k b w node = true) : ¬ Force k b w := by
  induction k generalizing b w node with
  | zero =>
    rw [verifyLower, Bool.not_eq_true', Force] at *
    intro h
    have yes := (cover_iff _ _).mpr h
    simp [yes] at ok
  | succ k ih =>
    simp only [verifyLower, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, Bool.or_eq_true] at ok
    intro good
    rcases good with h|h
    · have yes := (cover_iff _ _).mpr h
      simp [yes] at ok
    obtain ⟨safe,y,hy,later⟩ := h _ ok.1.2
    rcases ok.2 with win|ans
    · simp [win] at safe
    · exact ih _ _ _ (List.all_eq_true.mp ans _ hy) later

end CylinderSeven

