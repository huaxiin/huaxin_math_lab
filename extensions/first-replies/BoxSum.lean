import Combine
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet

def series (a : Int) (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => series a f n + f (a+n)

def area (a b : Int) (m n : Nat) (f : Square → Int) : Int :=
  series a (fun x => series b (fun y => f (x,y)) n) m

variable (a b : Int) (m n : Nat)
theorem sumAdd (f g : Int → Int) :
    series a (fun i => f i+g i) n=series a f n+series a g n := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,ih,series,series];omega

theorem sumSub (f g : Int → Int) :
    series a (fun i => f i-g i) n=series a f n-series a g n := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,ih,series,series];omega

theorem sumScale (k : Int) (f : Int → Int) :
    series a (fun i => k*f i) n = k*series a f n := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,ih,series,Int.mul_add]

theorem sumMono {f g : Int → Int} (h : ∀ i, f i≤g i) :
    series a f n≤series a g n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,series]
    have := h (a+n)
    omega

theorem sumConst (k : Int) : series a (fun _ => k) n=k*n := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp only [series,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]

theorem boxMono {f g : Square → Int} (h : ∀ i, f i≤g i) :
    area a b m n f ≤ area a b m n g :=
  sumMono _ _ (fun x => sumMono _ _ (fun y => h (x,y)))

theorem boxAdd (f g : Square → Int) :
    area a b m n (fun i => f i+g i) = area a b m n f + area a b m n g := by
  unfold area
  simp only [sumAdd]

theorem boxScale (k : Int) (f : Square → Int) :
    area a b m n (fun i => k*f i) = k*area a b m n f := by
  unfold area
  simp only [sumScale]

theorem boxConst (k : Int) :
    area a b m n (fun _ => k) = k*((m:Int)*n) := by
  simp only [area,sumConst]
  rw [Int.mul_assoc,Int.mul_comm (n:Int)]

theorem differences (f : Int → Int) :
    series a (fun i => f (i+1)-f i) n=f (a+n)-f a := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,ih,Int.natCast_succ,← Int.add_assoc]
    omega

theorem horizontal {l r : Int} (f : Square → Int) (z : ∀ i, l≤f i ∧ f i≤r) :
    area a b m n (delta .hori f)≤(r-l)*n := by
  let g := fun i => series b (fun j => f (i,j)) n
  have w : area a b m n (delta .hori f) = series a (fun i => g (i+1)-g i) m := by
    simp only [area,g,delta,walk,sumSub]
  rw [w,differences]
  have k := sumMono b n (f:=fun j => f (a+m,j)) (g:=fun _ => r) (fun j => (z _).2)
  have h := sumMono b n (f:=fun _ => l) (g:=fun j => f (a,j)) (fun j => (z _).1)
  rw [sumConst] at k h
  unfold g
  rw [Int.sub_mul];omega

theorem vertical {l r : Int} (f : Square → Int) (z : ∀ i, l≤f i ∧ f i≤r) :
    area a b m n (delta .vert f)≤(r-l)*m := by
  unfold area
  rw [← sumConst a m (r-l)]
  apply sumMono
  intro i
  rw [show (fun j => delta .vert f (i,j))=(fun j => f (i,j+1)-f (i,j)) from rfl,
      differences b n (fun j => f (i,j))]
  have := z (i,b+n)
  have := z (i,b)
  omega

theorem rising {l r : Int} (f : Square → Int) (z : ∀ i, l≤f i ∧ f i≤r) :
    area a b m n (delta .up f)≤(r-l)*m+(r-l)*n := by
  let g := fun i : Square => f (i.1,i.2+1)
  have w : delta .up f = (fun i => delta .vert f i+delta .hori g i) := by
    funext i;unfold delta g;simp only [walk];omega
  rw [w,boxAdd]
  have := horizontal a b m n g (fun i => z _)
  have := vertical a b m n f z
  omega

theorem falling {l r : Int} (f : Square → Int) (z : ∀ i, l≤f i ∧ f i≤r) :
    area a b m n (delta .down f)≤(r-l)*m+(r-l)*n := by
  let g := fun i : Square => f (i.1,i.2-1)
  let h := fun i => -g i
  have t (i) : -r≤h i ∧ h i≤ -l := by
    have : l≤g i ∧ g i≤r := z _
    unfold h
    omega
  have w : delta .down f = (fun i => delta .vert h i+delta .hori g i) := by
    funext i;obtain ⟨i,j⟩ := i;unfold delta h g;simp only [walk,Int.add_sub_cancel];omega
  rw [w,boxAdd]
  have := horizontal a b m n g (fun i => z _)
  have := vertical a b m n h t
  rw [show -l- -r=r-l by omega] at this
  omega

#print axioms rising
#print axioms falling
end Threats.Density

