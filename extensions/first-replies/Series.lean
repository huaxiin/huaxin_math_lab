import Paint
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

variable {f g : Int → Int} {a b : Int} {m n : Nat}

theorem upto (w : ∀ i : Int, a≤i → i<a+n → f i≤g i) :
    series a f n≤series a g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    rw [series,series]
    have := ih (fun i l u => w i l (by omega))
    have := w (a+k) (by omega) (by omega)
    omega

theorem uptoEq (w : ∀ i : Int, a≤i → i<a+n → f i=g i) :
    series a f n=series a g n :=
  sumAgree a n f g w

theorem nonneg (w : ∀ i, 0≤f i) : 0≤series a f n := by
  have t := sumMono a n (f:=fun _ => 0) w
  rwa [sumConst,Int.zero_mul] at t

theorem capSum (w : ∀ i, f i≤b) : series a f n≤b*n := by
  have t := sumMono a n (g:=fun _ => b) w
  rwa [sumConst] at t

theorem member (w : ∀ i, 0≤f i) {j : Int} (l : a≤j) (u : j<a+n) : f j ≤ series a f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [series]
    by_cases b : j=a+k
    · rw [b];have := nonneg (n:=k) (a:=a) w;omega
    have := ih (by omega)
    have := w (a+k)
    omega

theorem split (a : Int) (m n : Nat) (f : Int → Int) :
    series a f (m+n) = series a f m + series (a+m) f n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [←Nat.add_assoc,series,ih,series,Int.natCast_add,Int.add_assoc a,Int.add_assoc]

theorem translate (a b : Int) (n : Nat) (f : Int → Int) :
    series a (fun i => f (i+b)) n=series (a+b) f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,series,ih,show a+n+b=a+b+n by omega]

theorem offset (n : Nat) (f : Int → Int) (a : Int) :
    series 0 (fun j => f (a+j)) n = series a f n := by
  have := translate 0 a n f
  rw [Int.zero_add] at this
  rw [←this];exact uptoEq (by intro;intros;rw [Int.add_comm])

theorem minus (a : Int) (n : Nat) (f : Int → Int) (k : Int) :
    series a (fun i => f i-k) n = series a f n-k*n := by rw [sumSub,sumConst]

/-- Shift an interval of summation. Only the two ends need bounds. -/
theorem drift (k : Int) (f : Int → Int) (v : ∀ i, 0≤f i ∧ f i≤k)
    (a : Int) (l : Nat) (n : Nat) :
    series (a+l) f n ≤ series a f n+k*l ∧
    series a f n ≤ series (a+l) f n+k*l := by
  have t := split a l n f
  rw [Nat.add_comm,split] at t
  have := capSum (n:=l) (a:=a) (f:=f) (fun i => (v i).2)
  have := capSum (n:=l) (a:=a+n) (f:=f) (fun i => (v i).2)
  have := nonneg (n:=l) (a:=a) (f:=f) (fun i => (v i).1)
  have := nonneg (n:=l) (a:=a+n) (f:=f) (fun i => (v i).1)
  omega

theorem byShift (k : Int) (f : Int → Int) (v : ∀ i, 0≤f i ∧ f i≤k)
    (a : Int) (n : Nat) (b : Int) (t : Int) (p : -t≤b) (u : b≤t) :
    series a (fun i => f (i+b)) n ≤ series a f n+k*t ∧
    series a f n ≤ series a (fun i => f (i+b)) n+k*t := by
  rw [translate]
  have kz : 0≤k := Int.le_trans (v 0).1 (v 0).2
  by_cases g : 0≤b
  · have h := drift k f v a b.toNat n
    have w := Int.mul_le_mul_of_nonneg_left (show (b.toNat:Int)≤t by omega) kz
    rw [Int.toNat_of_nonneg g] at h w
    omega
  have h := drift k f v (a+b) (-b).toNat n
  have w := Int.mul_le_mul_of_nonneg_left (show ((-b).toNat:Int)≤t by omega) kz
  rw [show a+b+((-b).toNat:Int)=a by omega] at h
  omega

theorem regroup (f : Int → Int) (n : Nat) :
    series 0 f (n*6)=series 0 (fun i => six (fun j => f (6*i+j))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,split,ih,Int.zero_add]
    conv => rhs;rw [series,Int.zero_add]
    congr 1
    rw [show (↑(n*6:Nat):Int)=6*n by omega,←offset]
    simp [series,six]

#print axioms byShift
#print axioms regroup
end Threats.Density.Strict

