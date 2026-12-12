import Std
/-! Four by four module with four horizontal ports.  Cell numbers
    x+4*y are the physical tile, 16,17,18,19 are the ports. -/
namespace OuterSupport

def core : List (List Nat) :=
  [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],
   [0,5,10,15],[3,6,9,12],[1,4],[2,5,8],[1,6,11],
   [13,8],[14,9,4],[13,10,7]]
def targets : List (List Nat) := core ++ ((List.range 4).map fun y =>
   [4*y,4*y+2,4*y+3,16+y])
def cells := List.range 20
def put (mask i : Nat) : Nat := mask ||| (1 <<< i)
def free (b w : Nat) := cells.filter fun i => !(b ||| w).testBit i
def blackWins (b : Nat) := targets.any (fun row => row.all b.testBit)

-- It suffices to assign two private representatives to each live edge.
-- This explicit geometry test certifies that distinct edges meet at most once.
theorem geometry :
  targets.length = 16 ∧
  (targets.all fun g => g.all fun i => i < 20) = true ∧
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

def white := (include_str "port-white.dat").toUTF8
def black := (include_str "port-black.dat").toUTF8
def fetch (data : ByteArray) (i : Nat) :=
  digit data (3*i) + 90*digit data (3*i+1) + 8100*digit data (3*i+2)
def move (node x : Nat) := fetch white ((node-1)*20+x)

def upper : Nat → Nat → Nat → Nat → Bool
  | 0,b,w,_ => cover b w
  | k+1,b,w,node =>
    if node==0 then cover b w else
    (free b w).all fun x =>
      let y := move node x % 20
      !blackWins (put b x) && (free (put b x) w).contains y &&
        upper k (put b x) (put w y) (move node x / 20)

theorem upper_sound (k b w node) (ok : upper k b w node = true) : Force k b w := by
  induction k generalizing b w node with
  | zero => exact (cover_iff _ _).mp ok
  | succ k ih =>
    rw [upper] at ok
    split at ok
    · exact Or.inl ((cover_iff _ _).mp ok)
    right
    intro x legal
    have h := List.all_eq_true.mp ok x legal
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
    exact ⟨h.1.1,_,h.1.2,ih _ _ _ h.2⟩

def adversary := (include_str "port-lower.dat").toUTF8
def edge (node j : Nat) := fetch adversary ((node-1)*21+j)

def verifyLower : Nat → Nat → Nat → Nat → Bool
  | 0,b,w,_ => !(cover b w)
  | k+1,b,w,node =>
    let x := edge node 0
    !(cover b w) && (free b w).contains x &&
      (blackWins (put b x) || (free (put b x) w).all fun y =>
        verifyLower k (put b x) (put w y) (edge node (y+1)))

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

-- A second proof concerns the physical tile only, without any port.
def avail (b w : Nat) := (List.range 16).filter fun i => !(b ||| w).testBit i
def won (b : Nat) := core.any fun e => e.all b.testBit

def Win : Nat → Nat → Nat → Prop
  | 0,b,_ => won b = true
  | k+1,b,w => won b = true ∨ ∃ x ∈ avail b w,
      won (put b x) = true ∨ ((avail (put b x) w).isEmpty = false ∧
        ∀ y ∈ avail (put b x) w, Win k (put b x) (put w y))
def link (node j : Nat) := fetch black (5+(node-1)*18+j)
def testWin : Nat → Nat → Nat → Nat → Bool
  | 0,b,_,_ => won b
  | k+1,b,w,node => won b || (
      let x := link node 0
      (avail b w).contains x && (won (put b x) ||
        !(avail (put b x) w).isEmpty && (avail (put b x) w).all fun y => testWin k (put b x) (put w y) (link node (y+1))))

theorem testWin_sound (k b w node) (yes : testWin k b w node = true) : Win k b w := by
  induction k generalizing b w node with
  | zero => exact yes
  | succ k ih =>
    simp only [testWin,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at yes
    rcases yes with done | play
    · exact Or.inl done
    refine Or.inr ⟨_,play.1,?_⟩
    rcases play.2 with done | play
    · exact Or.inl done
    · rw [Bool.not_eq_true'] at play
      exact Or.inr ⟨play.1, fun y hy => ih _ _ _ (List.all_eq_true.mp play.2 y hy)⟩

-- Preparation either wins outright or occupies the selected three cells
-- leaving the fourth empty. An early reply outside gives Black a win.
def mark (r : List Nat) (e b w : Nat) :=
  r.all b.testBit && (e == 16 || !(b ||| w).testBit e)
def Prepare (r : List Nat) (e : Nat) : Nat → Nat → Nat → Prop
  | 0,b,w => mark r e b w = true ∨ Win 8 b w
  | k+1,b,w => mark r e b w = true ∨ Win 8 b w ∨
      ∃ x ∈ avail b w, Win 8 (put b x) w ∧
         ∀ y ∈ avail (put b x) w, Prepare r e k (put b x) (put w y)
def checkPrep (r : List Nat) (e : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,b,w,p => mark r e b w || testWin 8 b w (p/2)
  | k+1,b,w,p => mark r e b w ||
    (if p%2==1 then testWin 8 b w (p/2)
     else
       let node := p/2
       let x := link node 0
       (avail b w).contains x && testWin 8 (put b x) w (link node 17) &&
        (avail (put b x) w).all fun y =>
          checkPrep r e k (put b x) (put w y) (link node (y+1)))

theorem prep_sound (r e k b w p) (yes : checkPrep r e k b w p = true) :
    Prepare r e k b w := by
  induction k generalizing b w p with
  | zero =>
    rw [checkPrep, Bool.or_eq_true] at yes
    exact yes.imp id (testWin_sound _ _ _ _)
  | succ k ih =>
    rw [checkPrep, Bool.or_eq_true] at yes
    rcases yes with done | play
    · exact Or.inl done
    right
    split at play
    · exact Or.inl (testWin_sound _ _ _ _ play)
    simp only [Bool.and_eq_true,List.contains_iff_mem] at play
    exact Or.inr ⟨_,play.1.1,testWin_sound _ _ _ _ play.1.2,
      fun y hy => ih _ _ _ (List.all_eq_true.mp play.2 y hy)⟩

-- For e=16 no assertion is made about the other cell.
def checkInner :=
  checkPrep [4,5,6] 7 5 0 0 (2*fetch black 3) &&
  checkPrep [5,6,7] 16 5 0 0 (2*fetch black 4)

def checkAll :=
  checkPrep [0,1,2] 3 5 0 0 (2*fetch black 0) &&
  checkPrep [1,2,3] 0 5 0 0 (2*fetch black 1) &&
  checkPrep [0,1,3] 2 5 0 0 (2*fetch black 2)

/- Simultaneous switching.  Bits of r indicate rows already offered to
   the interval game.  A row not offered and with saturated support
   cannot be offered later.  It has to be defended as a full row. -/
def strip (j : Nat) := [4*j,4*j+1,4*j+2,4*j+3]
def support (j : Nat) := if j == 0 || j == 3 then [4*j,4*j+2,4*j+3] else [4*j+3]
def openRow (b w r j : Nat) : Bool :=
  decide (j < 4) && !r.testBit j && !((strip j).any w.testBit) &&
    !((support j).all b.testBit)
def activeGoals (w r : Nat) :=
  (core ++ (((List.range 4).filter fun j => !r.testBit j).map strip)).filter
    fun e => !(e.any w.testBit)
def pending (b _w r : Nat) : Prop :=
  won b = false ∧ ∀ j ∈ List.range 4, r.testBit j = false →
      (strip j).all b.testBit = false
def safeB (b r : Nat) : Bool :=
  !won b && (List.range 4).all fun j => r.testBit j || !((strip j).all b.testBit)
theorem safeB_sound (b w r) (h : safeB b r = true) : pending b w r := by
  simp only [safeB,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true] at h
  exact ⟨h.1, fun j hj hx => (h.2 j hj).resolve_left (by simp [hx])⟩

def Guard (b w r : Nat) := Assign (activeGoals w r) (avail b w)
def guardB (b w r : Nat) := assignB (activeGoals w r) (avail b w)
theorem guard_sound (b w r) (h : guardB b w r = true) : Guard b w r :=
  (assign_iff _ _).mp h

def Sustain : Nat → Nat → Nat → Nat → Prop
  | 0,b,w,r => Guard b w r
  | k+1,b,w,r => Guard b w r ∨
      (pending b w r ∧ ∀ x ∈ avail b w, won (put b x) = false ∧
        ((∃ y ∈ avail (put b x) w, Sustain k (put b x) (put w y) r) ∨
         (∃ j, openRow b w r j = true ∧ Sustain k (put b x) w (put r j))))

def switchData := (include_str "switch.dat").toUTF8
def rootIndex := fetch switchData 0
def nextMove (node x : Nat) := fetch switchData (1+(node-1)*16+x)
def replay : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,b,w,r,_ => guardB b w r
  | k+1,b,w,r,node =>
    if node==0 then guardB b w r else
      safeB b r && (avail b w).all fun x =>
        let n := nextMove node x
        let a := n%20
        !won (put b x) &&
          if a < 16 then (avail (put b x) w).contains a &&
              replay k (put b x) (put w a) r (n/20)
          else openRow b w r (a-16) &&
              replay k (put b x) w (put r (a-16)) (n/20)

theorem replay_sound (k b w r node) (ok : replay k b w r node = true) :
    Sustain k b w r := by
  induction k generalizing b w r node with
  | zero => exact guard_sound _ _ _ ok
  | succ k ih =>
    rw [replay] at ok
    split at ok
    · exact Or.inl (guard_sound _ _ _ ok)
    rw [Bool.and_eq_true] at ok
    refine Or.inr ⟨safeB_sound _ _ _ ok.1, ?_⟩
    intro x hx
    have v := List.all_eq_true.mp ok.2 x hx
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at v
    refine ⟨v.1,?_⟩
    have g := v.2
    split at g
    · simp only [Bool.and_eq_true,List.contains_iff_mem] at g
      exact Or.inl ⟨_,g.1,ih _ _ _ _ g.2⟩
    · simp only [Bool.and_eq_true] at g
      exact Or.inr ⟨_,g.1,ih _ _ _ _ g.2⟩

end OuterSupport

