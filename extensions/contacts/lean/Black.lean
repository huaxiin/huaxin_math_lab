module
public import Packet
@[expose] public section

/-! # Attacking DAGs

A child NOT using w still works after White w. Intersect the supports of
all cited child attacks and single-cell threats. An empty intersection
covers every White reply, including any move outside the board.
-/
namespace Contacts.Black
abbrev Claim := Game × Nat
def Valid (r : Claim) := Attack r.2 r.1
def dead : Claim := ([0],0)
theorem dead_valid : Valid dead := fun s => (hold_now s) (List.mem_cons_self ..)

def clash : List Claim → Nat
  | [] => 0
  | [c] => support c.1
  | c::d::ds => support c.1 &&& clash (d::ds)
def height : List Claim → Nat
  | [] => 0
  | c::cs => max c.2 (height cs)
theorem height_ge {l : List Claim} {c} (hc : c ∈ l) : c.2 ≤ height l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    simp only [height]
    rcases List.mem_cons.mp hc with h|h
    · subst c; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem clash_hit {l : List Claim} {i} (ne : l ≠ [])
    (h : ∀ c ∈ l, Has (support c.1) i) : Has (clash l) i := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    cases t with
    | nil => exact ha
    | cons b es =>
      exact has_and.mpr ⟨ha,ih (by simp) (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

def singles (h : Game) : List Claim :=
  (h.filter fun e => bit e.log2 == e).map (fun e => ([e],1))

theorem single_valid {h r} (t : r ∈ singles h) :
    Valid r ∧ Refines h r.1 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp t
  obtain ⟨he,hbit⟩ := List.mem_filter.mp he
  rw [beq_iff_eq] at hbit
  constructor
  · intro s
    have z : cut e.log2 e = 0 := by rw [cut,hbit,Nat.and_self,Nat.xor_self]
    obtain ⟨w,_,hw⟩ := (show Hold 1 [e] from s).2 e.log2
    exact hold_now hw (mem_W.mpr ⟨mem_B.mpr ⟨e, List.mem_cons_self, z⟩,not_has_zero⟩)
  · intro d hd
    have h' : d = e := List.mem_singleton.mp hd
    exact ⟨e,he,h' ▸ sub_refl _⟩

def step (g : Game) (b : Nat) (children : List Claim) : Option Nat :=
  let h := takeB g b
  if h.contains 0 then some 1 else
  let cs := singles h ++ children
  if !cs.isEmpty && clash cs == 0 && children.all (fun c => fits h c.1)
  then some (1 + height cs) else none

theorem step_sound {g b cs t} (v : ∀ c ∈ cs, Valid c)
    (ok : step g b cs = some t) : Attack t g := by
  unfold step at ok
  dsimp only at ok
  split at ok
  next z =>
    cases ok
    intro s
    obtain ⟨w,_,k⟩ := s.2 b
    exact hold_now k <| mem_W.mpr ⟨List.contains_iff_mem.mp z,not_has_zero⟩
  next =>
    split at ok
    next test =>
      cases ok
      let l := singles (takeB g b) ++ cs
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq,List.all_eq_true] at test
      obtain ⟨⟨hn,hz⟩,hf⟩ := test
      intro s
      rw [Nat.add_comm 1] at s
      obtain ⟨w,_,hw⟩ := s.2 b
      have seen : ∀ c ∈ l, Has (support c.1) w := by
        intro c hc
        have data : Valid c ∧ Refines (takeB g b) c.1 := by
          rcases List.mem_append.mp hc with h|h
          · exact single_valid h
          · exact ⟨v _ h,fits_iff.mp (hf _ h)⟩
        apply Classical.byContradiction
        intro hp
        have q := hold_mono (refW data.2 w) (hold_le (height_ge hc) hw)
        rw [pass_w hp] at q
        exact data.1 q
      have x := clash_hit hn seen
      rw [hz] at x
      exact not_has_zero x
    next => contradiction

def readAt (a : Array Claim) (i : Nat) := (a[i]?).getD dead
def Invariant (a : Array Claim) := ∀ c ∈ a, Valid c
theorem readAt_sound {a i} (iv : Invariant a) : Valid (readAt a i) := by
  unfold readAt
  by_cases h : i < a.size
  · rw [Array.getElem?_eq_getElem h]
    exact iv _ (Array.getElem_mem h)
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    exact dead_valid

def play (d : ByteArray) (base : Game) : Nat → Nat → Array Claim → Claim
  | 0, _, a => readAt a (a.size-1)
  | n+1, j, a =>
    let (m,j) := num d j
    let (f,j) := num d j
    let (b,j) := num d j
    let (k,j) := num d j
    let (ids,j) := collect d k j []
    let g := restrictG base m f
    match step g b (ids.map (readAt a)) with
    | none => dead
    | some t => play d base n j (a.push (g,t))

theorem play_sound {d base n j a} (iv : Invariant a) : Valid (play d base n j a) := by
  induction n generalizing j a with
  | zero => exact readAt_sound iv
  | succ n ih =>
    rw [play]
    dsimp only
    split
    next => exact dead_valid
    next t ok =>
      apply ih
      intro c hc
      rcases Array.mem_push.mp hc with h|rfl
      · exact iv _ h
      · refine step_sound ?_ ok
        intro y hy
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
        exact readAt_sound iv

def result (d : ByteArray) (base : Game) :=
  let (n,j) := num d 0
  play d base n j #[]

def check (d : ByteArray) (base g : Game) (t : Nat) : Bool :=
  let r := result d base
  decide (r.2 ≤ t) && fits g r.1

theorem check_sound {d base g t} (h : check d base g t = true) : Attack t g := by
  have v : Valid (result d base) := play_sound (by simp [Invariant])
  obtain ⟨le,r⟩ := Bool.and_eq_true_iff.mp h
  exact fun s => v <| hold_mono (fits_iff.mp r) (hold_le (of_decide_eq_true le) s)

#print axioms check_sound
end Contacts.Black
