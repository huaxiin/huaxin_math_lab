import Std

namespace AlternatingSweep

/- A row history is a base-four integer; its low digit is the newest column. -/
def digit (w i : Nat) : Nat := (w / 4^i) % 4

def rank (parity x : Nat) : Nat :=
  if parity == 0 then #[0,3,1,2][x]! else #[2,1,3,0][x]!

def weight (parity w len x : Nat) : Int := Id.run do
  let ds := List.range (min 3 len)
  let pos := ds.any (fun i => (digit w i : Int) + (i+1 : Nat) == x)
  let neg := ds.any (fun i => (digit w i : Int) - (i+1 : Nat) == x)
  let repeats : Int := (if pos then 1 else 0) + (if neg then 1 else 0)
  let missing : Nat := if len == 6 then
    ((List.range 4).filter (fun col =>
      col != x && !(List.range 6).any (fun i => digit w i == col))).length
    else 0
  let g := 3 + 4*repeats - 2*(rank parity x : Int)
  return 108*g + 72*(missing : Int) - 44

def prefixCost (k w : Nat) : Int := Id.run do
  let mut c : Int := 0
  let mut past := 0
  for y in [0:k] do
    let x := digit w (k-1-y)
    c := c + weight (y%2) past y x
    past := 4*past+x
  return c

def next (i x : Nat) : Nat :=
  (1 - i/4096)*4096 + (i%1024)*4+x

def checked : Bool := Id.run do
  let edges := Array.ofFn (n := 8192) (fun i =>
    Array.ofFn (n := 4) (fun x => weight (i.val/4096) (i.val%4096) 6 x.val))
  let starts := Array.ofFn (n := 4096) (fun w => prefixCost 6 w.val)
  let mut q := starts ++ Array.replicate 4096 (1000000 : Int)
  for _ in [0:28] do
    let mut updated := q
    for i in [0:8192] do
      for x in [0:4] do
        let j := next i x
        let cost := q[i]! + edges[i]![x]!
        if cost < updated[j]! then updated := updated.set! j cost
    q := updated
  for k in [0:6] do
    for w in [0:4^k] do
      if prefixCost k w < -1120 then return false
  for i in [0:8192] do
    if q[i]! < -1120 then return false
    if i < 4096 && q[i]! > starts[i]! then return false
    for x in [0:4] do
      if q[next i x]! > q[i]! + edges[i]![x]! then return false
  return true

set_option maxRecDepth 100000 in
theorem checked_transfer_certificate : checked = true := by native_decide

theorem eliminate {h t k b δ m : Int}
    (b_le : b ≤ 2) (cup : 0 ≤ 22*t-10*h+60-12*k-3*b)
    (vertical : m ≤ 19*t-10*h+54-3*k-6*δ)
    (weight_bound : 44*k-1120 ≤ 3*(36*(3*k+4*δ-2*t+2*b)+24*m)) :
    145*h-1074 ≤ 238*t := by omega

theorem small_top {h t k : Int} (height : 22 ≤ h) (small : h-k ≤ 6)
    (blocked_rows : k ≤ t) : 145*h-1074 ≤ 238*t := by omega

theorem enough_bottom_rows {h t k b : Int} (height : 22 ≤ h)
    (b_le : b ≤ 2) (cup : 0 ≤ 22*t-10*h+60-12*k-3*b)
    (rank_bound : t ≤ 3*k+b) : 3 ≤ k := by omega

end AlternatingSweep
