module
public import Library
public import Upper
@[expose] public section
namespace Contacts

def revCell (i : Nat) : Nat := if i < 32 then i ^^^ 28 else i
def revMask (e : Nat) := cardMask
  (((List.range 33).filter (fun k => e.testBit k)).map revCell)
def upside (g : Game) : Game :=
  if support g < 2^33 then g.map revMask else []

theorem rev_involution (i : Nat) : revCell (revCell i) = i := by
  by_cases z : i < 32
  · exact (by decide +kernel : ∀ k : Fin 32, revCell (revCell k.val) = k.val) ⟨i,z⟩
  · simp [revCell,z]

theorem reversed_safe {g} (s : Safe g) : Safe (upside g) := by
  unfold upside; split
  next b =>
    intro k
    refine hold_rename rev_involution ?_ (s k)
    intro e he
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp he
    refine ⟨t,m,fun i hi => ?_⟩
    have h := Nat.ge_two_pow_of_testBit (has_support.mpr ⟨t,m,hi⟩)
    have lim : i < 33 := Nat.lt_of_not_ge fun r =>
      Nat.not_le_of_lt b (Nat.le_trans (Nat.pow_le_pow_right (by decide) r) h)
    apply has_support.mpr
    exact ⟨bit (revCell i),List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr lim,hi⟩,rfl⟩,rfl⟩,has_bit.mpr rfl⟩
  next => exact empty_safe

def libraryOK := ∀ g ∈ library, Safe g
def expanded := library ++ library.map upside
def covers (g : Game) : Bool := expanded.any (fun s => fits s g)
theorem use_library (ok : libraryOK) {g} (p : covers g = true) : Safe g := by
  obtain ⟨d,h,q⟩ := List.any_eq_true.mp p
  apply safe_mono (fits_iff.mp q)
  rcases List.mem_append.mp h with h|h
  · exact ok d h
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact reversed_safe (ok _ hs)

def table17 : List (Nat × Row) := [
  (8,[4,1,0,4,2,1,1,4]),
  (4,[4,1,1,4,1,1,1,4]),
  (8,[4,1,0,4,2,1,1,4]),
  (13,[1,4,0,4,0,3,1,4]),
  (1,[0,4,2,3,4,4,0,0]),
  (8,[4,1,0,4,2,1,1,4]),
  (4,[4,1,0,4,1,1,2,4]),
  (13,[1,4,0,4,0,3,1,4]),
  (13,[0,4,1,4,0,3,1,4]),
  (4,[4,1,1,4,1,1,1,4]),
  (13,[0,4,1,4,0,3,1,4]),
  (1,[1,4,2,4,0,1,1,4]),
  (8,[4,1,0,4,2,1,1,4]),
  (8,[4,1,0,4,2,1,1,4]),
  (4,[4,2,0,4,1,1,1,4]),
  (13,[0,4,1,4,0,3,1,4])]

def table16 : List (Nat × Row) := [
  (8,[4,1,0,4,2,1,1,4]),
  (4,[4,1,1,4,1,1,1,4]),
  (8,[4,1,0,4,2,1,1,4]),
  (13,[1,4,0,3,0,3,1,4]),
  (1,[0,4,0,3,3,4,2,0]),
  (8,[4,1,0,4,2,1,1,4]),
  (4,[4,1,0,4,1,1,2,4]),
  (13,[0,4,1,3,3,4,1,0]),
  (13,[1,4,3,0,0,3,2,3]),
  (4,[4,1,1,4,1,1,1,4]),
  (8,[4,1,0,4,2,1,0,4]),
  (1,[1,4,2,3,0,1,1,4]),
  (8,[4,1,0,4,2,1,1,4]),
  (8,[4,1,0,4,2,1,1,4]),
  (4,[4,2,0,4,1,1,1,4]),
  (13,[3,4,1,0,0,3,1,4])]

def fixedReply : List Nat := [1,4,8,1,1,8,1,13,13,4,13,1,13,8,1,13,17,20,29,17,17,24,20,29,29,20,29,17,29,24,20,29]
def normalReply : List Nat := [1,4,8,1,0,8,4,8,0,4,8,1,8,8,4,8]

def expandRow (menu : List (Nat × Row)) (b : Nat) : Nat × Row :=
  let (w,r) := menu[if b < 16 then b else revCell b]?.getD (0,[])
  if b < 16 then (w,r) else (revCell w,r.drop 4 ++ r.take 4)

def checkRow (p : Row) (k : Nat) : Bool :=
  p.length == 8 && p.all (· ≤ 4) && decide (k ≤ score p)

theorem row_valid {r k} (p : checkRow r k = true) : Profile r ∧ k ≤ score r := by
  simpa [checkRow,Profile,List.all_eq_true] using p

def ordinaryTest (b : Nat) : Bool :=
  let (w,a) := expandRow table17 b
  checkRow a 17 && decide (w < 32) && w != b &&
      covers (turn (named a ++ pairs ins) b w)

def reserveTest (b : Nat) : Bool :=
  let (w,a) := expandRow table16 b
  checkRow a 16 && decide (w < 32) && w != b &&
      covers (turn (named a ++ pairs ins ++ common) b w)

def freshRow : Row := [4,1,1,4,1,1,1,4]
def fixedTest (b : Nat) : Bool :=
  let w := fixedReply[b]?.getD 0
  decide (w < 32) && w != b && covers (turn (named fixedRow) b w)

def checkNormal (b : Nat) :=
  let w := normalReply[if b<16 then b else revCell b]?.getD 0
  let w := if b < 16 then w else revCell w
  decide (w < 32) && w != b && covers (turn (core ++ ins) b w)

def checkSpecial (b : Nat) :=
  let w := mate b
  decide (w < 32) && w != b && largeGood.all fun a => covers (forbidden b a)

def rescue (b : Nat) := if b=4 then 1 else if b=8 then 13 else if b=20 then 4 else 29
def checkRescue (b : Nat) :=
  let w := rescue b
  decide (w < 32) && w != b && covers (turn ((H ++ [P]) ++ ins) b w)

def localTests :=
  (List.range 32).all (fun b => ordinaryTest b && reserveTest b && fixedTest b &&
    (if exceptions.contains b then checkSpecial b && checkRescue b else checkNormal b))

end Contacts
