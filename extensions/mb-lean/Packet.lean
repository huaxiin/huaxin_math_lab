module
public import Game
@[expose] public section

/-! Computable building blocks for the two replay checkers. Decoding is
untrusted: the soundness theorems quantify over arbitrary byte arrays,
including the empty array, and arbitrary move and mask fields. -/
namespace Contacts

def fits (g h : Game) : Bool :=
  h.all fun e => g.any fun d => d &&& e == d

theorem fits_iff {g h} : fits g h = true ↔ Refines g h := by
  simp [fits,List.all_eq_true,List.any_eq_true,Refines,subset_iff]

/-- ASCII digits in base 32, low digit first, bit 5 means 'more'. -/
@[inline] def oct (d : ByteArray) (i : Nat) := (d[i]?.getD 0).toNat - 33
def numberAux (d : ByteArray) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, i, z, _ => (z,i)
  | fuel+1, i, z, s =>
    let a := oct d i
    let v := z + ((a % 32) <<< s)
    if a < 32 then (v, i+1) else numberAux d fuel (i+1) v (s+5)

opaque num (d : ByteArray) (i : Nat) : Nat × Nat := numberAux d 40 i 0 0
def collect (d : ByteArray) : Nat → Nat → List Nat → List Nat × Nat
  | 0, i, acc => (acc,i)
  | n+1,i,acc =>
    let (x,k) := num d i
    collect d n k (x::acc)

def restrictAux (f : Nat) : Game → Nat → Game → Game
  | [], _, es => es
  | e :: l, a, es =>
    if a == 0 then es else
    restrictAux f l (a >>> 1) (if a &&& 1 != 0 then (e &&& f) :: es else es)

def restrictG (base : Game) (a f : Nat) : Game := restrictAux f base a []

def cardMask (l : List Nat) := support (l.map bit)
def line (x step n : Nat) := cardMask ((List.range n).map fun t => x + t * step)
def across (h : Nat) : Game :=
  ((List.range h).map (fun y => line (4*y) 1 4)) ++
  ((List.range (h-3)).map (fun y => line (4*y) 5 4)) ++
  ((List.range (h-3)).map (fun y => line (4*y+3) 3 4))
def obligations (h : Nat) : Game :=
  (List.range (h/4)).flatMap fun j =>
    [cardMask [16*j+1,16*j+4], cardMask [16*j+8,16*j+13]]
def verticals (h : Nat) : Game :=
  ((List.range (h-6)).flatMap fun y =>
    (List.range 4).map fun x => line (4*y+x) 4 7)

/-- Every H4, both D4s, every V7 and the two required pairs per four rows. -/
def band (h : Nat) : Game := across h ++ verticals h ++ obligations h

end Contacts
