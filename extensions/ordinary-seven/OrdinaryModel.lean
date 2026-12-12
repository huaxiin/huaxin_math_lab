import Std
namespace Ordinary
abbrev Family := List (List Nat)
abbrev Pair := Nat × Nat

def five : List String :=
  ["..BBBBB","W.BWBBW","B..WWBW","WBWBWWW","WBBWBWW","BBWWWBW","WBBBWWB"]
def six : List String :=
  ["..BBBB.W","W.BWWBWB","WBBBBWWW","BBW.WWBW","BBBWBWBW","W.WWWBBW","BBWWWWBB"]

def width (p : List String) := p.head!.length
def cells (p : List String) (c : Char) : List Nat :=
  let a := p.flatMap String.toList
  (List.range a.length).filter fun i => a[i]! == c
def free (p : List String) := cells p '.'
def regular (p : List String) : Bool :=
  p.all (fun r => r.length == width p &&
      r.toList.all fun c => c == '.' || c == 'B' || c == 'W') &&
    (cells p 'W').length == (cells p 'B').length

-- Rows from the top, columns from the left. All four directions of sevens.
def goals (h n : Nat) : Family :=
  let seg (a d : Nat) := (List.range 7).map fun i => a + d*i
  ((List.range h).flatMap fun y =>
     (List.range (n-6)).map fun x => seg (y*n+x) 1) ++
  ((List.range (h-6)).flatMap fun y =>
     (List.range n).map fun x => seg (y*n+x) n) ++
  ((List.range (h-6)).flatMap fun y =>
     (List.range (n-6)).map fun x => seg (y*n+x) (n+1)) ++
  ((List.range (h-6)).flatMap fun y =>
     (List.range (n-6)).map fun x => seg (y*n+x+6) (n-1))

def live (p : List String) : Family :=
  let s := (goals p.length (width p)).filter fun e => !(e.any (cells p 'W').contains)
  s.map fun e => e.filter (free p).contains

def pairs (f : List Nat) : List Pair :=
  f.flatMap fun x => (f.filter fun y => decide (x < y)).map fun y => (x,y)
def hits (a : Pair) (e : List Nat) : Bool := e.contains a.1 && e.contains a.2
def without (a : Pair) (f : List Nat) := (f.erase a.1).erase a.2

-- The number k bounds the number of disjoint pairs.
def Admits : Nat → List Nat → Family → Prop
  | 0,_,es => es = []
  | k+1,f,es => es = [] ∨
      ∃ a ∈ pairs f, Admits k (without a f) (es.filter fun e => !hits a e)
def matchB : Nat → List Nat → Family → Bool
  | 0,_,es => es.isEmpty
  | k+1,f,es => es.isEmpty ||
      (pairs f).any fun a => matchB k (without a f) (es.filter fun e => !hits a e)
theorem match_iff (k f es) : matchB k f es = true ↔ Admits k f es := by
  induction k generalizing f es with
  | zero => simp [matchB,Admits]
  | succ k ih =>
    simp only [matchB,Admits,Bool.or_eq_true,List.isEmpty_iff,List.any_eq_true,ih]

def reply (es : Family) (x y : Nat) :=
  (es.filter fun e => !(e.contains y)).map fun e => e.erase x
def InOne (p : List String) : Prop :=
  let f := free p
  let es := live p
  (¬ Admits (f.length/2) f es) ∧ ∀ x ∈ f,
    (∀ e ∈ es, e.erase x ≠ []) ∧
    ∃ y ∈ f.erase x, Admits ((f.length-2)/2) ((f.erase x).erase y) (reply es x y)
def check (p : List String) : Bool :=
  let f := free p
  let es := live p
  !(matchB (f.length/2) f es) && f.all fun x =>
    (es.all fun e => !((e.erase x).isEmpty)) &&
    (f.erase x).any fun y =>
      matchB ((f.length-2)/2) ((f.erase x).erase y) (reply es x y)
theorem verified (p) : check p = true → InOne p := by
  simp [check, InOne, Bool.eq_false_iff, match_iff]

def small (k n : Nat) : Family :=
  let f := List.range n
  let possible := ((List.range (2^n)).map fun v => f.filter v.testBit).filter
     fun e => decide (2 ≤ e.length)
  ((List.range possible.length).filter k.testBit).map fun i => possible[i]!
def noFork (es : Family) : Bool :=
  let hard := es.filter fun e => e.length == 2
  hard.all fun a => hard.all fun b => a == b || !(a.any b.contains)
def testSmall (n : Nat) : Bool :=
  (List.range (2^11)).all fun k =>
    let es := small k n
    !(noFork es) || matchB (n/2) (List.range n) es
theorem small_sound {n} (h : testSmall n = true) :
    ∀ k ∈ List.range (2^11), noFork (small k n) = true →
        Admits (n/2) (List.range n) (small k n) := by
  intro k hk ok
  have val := List.all_eq_true.mp h k hk
  simp only [ok, Bool.not_true, Bool.false_or, match_iff] at val
  exact val
end Ordinary

