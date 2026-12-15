module
public import Packet
@[expose] public section

/-! Local board coordinates. A profile lists the four lower counts and
the four upper counts, each between zero and four. A count t > 0 is
represented by its shortest segment (length 8 - t). -/
namespace Contacts

abbrev Row := List Nat
def fixedRow : Row := [0,1,0,4,0,1,1,4]
def vertical (x y n : Nat) := line (4*y+x) 4 n
def seven (i : Nat) := vertical (i/2) (i%2) 7
def ins : Game := (List.range 8).map seven
def choose (a : Nat) : Game :=
  ((List.range 8).filter fun i => a.testBit i).map seven

def H : Game := across 8 ++
  [[2,5,8],[1,6,11],[23,26,29],[20,25,30],[1,4],[24,29]].map cardMask
def P := cardMask [8,13]
def Q := cardMask [17,20]
def core : Game := H ++ [P,Q]
def softer : Game := H ++ [P ||| bit 32, Q ||| bit 33]

def bands (a : Row) : Game :=
  (a.zipIdx).flatMap fun (t,i) =>
    if t = 0 then [] else [vertical (i%4) (if i<4 then 0 else t) (8-t)]
def named (a : Row) := core ++ bands a

/-- At most one of the eight sevens may be completed (forbid every union). -/
def doubles : Game :=
  (List.range 8).flatMap fun j => (List.range j).map fun i => seven i ||| seven j

def withTag (l : Game) (z : Nat) := l.map fun e => e ||| bit z
def common := withTag ins 32
def joint (a : Row) := named a ++ doubles
def tagged (a : Row) := joint a ++ common
def score (a : Row) := a.sum

def exceptions := [4,8,20,24]
def mate (b : Nat) := if b = 4 then 1 else if b = 8 then 13 else if b = 20 then 17 else 29
def smallBad := [3,193,194]
def largeGood := [252,125,189,126,190]

def forbidden (b a : Nat) := turn (core ++ choose a) b (mate b)
def forced4 (a : Row) := turn (named a) 4 1
def afterTag (a : Row) := turn (named a ++ common) 4 1

theorem pair_forces {g : Game} {b w : Nat} (neq : b ≠ w)
    (h : bit b ||| bit w ∈ g) {v : Nat} (s : Safe (turn g b v)) : v = w := by
  have z : cut b (bit b ||| bit w) = bit w := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    change Has (cut b (bit b ||| bit w)) i ↔ Has (bit w) i
    simp only [has_cut,has_bit,has_or]
    by_cases ne : i = b
    · subst i; simp [Ne.symm neq]
    · simp [ne,Ne.symm ne]
  apply Classical.byContradiction
  intro no
  have ht : bit w ∈ turn g b v :=
    mem_W.mpr ⟨mem_B.mpr ⟨_,h,z⟩,fun p => no (has_bit.mp p).symm⟩
  obtain ⟨_,_,r⟩ := uniform_reply s w
  have zero : cut w (bit w) = 0 := by simp [cut]
  exact hold_now (r 0) (mem_W.mpr ⟨mem_B.mpr ⟨_,ht,zero⟩,not_has_zero⟩)

def boards (r : List Row) (f : Row → Game) : List Game := r.map f
def fourBoards (r : List Row) := boards r (fun a => turn (softer ++ bands a) 4 1)
def noBoards : List Game := exceptions.flatMap fun b => smallBad.map (forbidden b)

end Contacts
