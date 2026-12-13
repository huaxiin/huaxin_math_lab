import Density
noncomputable section
open Classical
namespace Flex.Grid.Boundary
open Board Window
variable {u v : Window} {p : Pt} {i j : Nat} {w h : Nat} {S : List Window}
theorem index (u : Window) (i : Nat) : axis u.dir (u.point i)=u.lo+i := by
  unfold point
  cases u.dir <;> rfl

theorem onLine (g : real w h u) (i : Nat) (n : i≤6) :
    u.covers 6 (u.point i) ∧ inside w h (u.point i) := by
  obtain ⟨d,p,rfl,b⟩ := g
  have e : (win d p).point i=squareAt d p i := by
    cases d <;> simp [point,win,squareAt] <;> omega
  rw [e,ordinary]
  exact ⟨⟨_,n,rfl⟩,b i n⟩

theorem pointAt (g : real w h u) (n : u.lo≤i) (m : i≤u.lo+6) :
    ∃ q, u.covers 6 q ∧ axis u.dir q=i :=
  ⟨_,(onLine g (i-u.lo) (by omega)).1,by rw [index];omega⟩

def simple (S : List Window) :=
  ∀ u∈S, ∀ v∈S, ∀ p q, u.covers 6 p → u.covers 6 q →
    v.covers 6 p → v.covers 6 q → p≠q → u=v

def arm (d : Dir) (p : Pt) (up : Bool) (u : Window) :=
  u.dir=d ∧ u.covers 6 p ∧
    (if up then axis d p<u.lo+6 else u.lo<axis d p)

theorem uniqueArm {d : Dir} {up : Bool} (s : simple S)
    (all : ∀ z∈S, real w h z) (a : u∈S) (b : v∈S) (l : arm d p up u)
    (r : arm d p up v) : u=v := by
  let i := if up then axis d p+1 else axis d p-1
  have g := l.2.1
  have h0 := r.2.1
  unfold covers at g h0
  rw [l.1] at g; rw [r.1] at h0
  have z := l.2.2
  have t := r.2.2
  have f : u.lo≤i ∧ i≤u.lo+6 ∧ v.lo≤i ∧ i≤v.lo+6 ∧ axis d p≠i := by
    unfold i; cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  obtain ⟨q,m,k⟩ := pointAt (all _ a) f.1 f.2.1
  rw [l.1] at k
  have c : v.covers 6 q := by
    have y := m.1
    rw [l.1] at y
    unfold covers
    rw [r.1,k]
    exact ⟨y.trans (g.1.symm.trans h0.1),f.2.2.1,f.2.2.2.1⟩
  exact s _ a _ b _ q l.2.1 m r.2.1 c (fun eq => f.2.2.2.2 (eq.symm ▸ k))

def upper (d : Dir) (p : Pt) :=
  if d=.east then 42 else 36*(1-p.2/6)
def lower (d : Dir) (p : Pt) :=
  if d=.east then 0 else 36*(p.2/6)
def amount (d : Dir) (p : Pt) (u : Window) :=
  (if arm d p true u then upper d p else 0) +
  (if arm d p false u then lower d p else 0)
def toll (u : Window) (p : Pt) :=
  amount .east p u + amount .north p u + amount .rise p u + amount .fall p u

theorem limit {α : Type} {f : α → Prop} {m : Nat} (s : List α) (n : s.Nodup)
    (one : ∀ u∈s,∀ v∈s, f u → f v → u=v) :
    total s (fun u => if f u then m else 0) ≤ m := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨e,z⟩ := List.nodup_cons.mp n
    rw [t1]
    by_cases t : f a
    · have clear : total s (fun u => if f u then m else 0) = 0 := by
        have none (x) (b : x∈s) : ¬ f x := fun l =>
          e (one x (List.mem_cons_of_mem _ b) a List.mem_cons_self l t ▸ b)
        unfold total
        have eq : s.map (fun u => if f u then m else 0) = s.map (fun _ => 0) :=
          List.map_congr_left (fun x p => ite_eq_right (none x p))
        have zero (q : List α) : (q.map (fun _ => (0:Nat))).sum = 0 := by
          induction q with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        exact eq.symm ▸ zero s
      simp [clear,t]
    rw [ite_eq_right t,Nat.zero_add]
    exact ih z (fun _ l _ r => one _ (List.mem_cons_of_mem _ l) _ (List.mem_cons_of_mem _ r))

theorem cap (n : S.Nodup) (s : simple S) (a : ∀ z∈S, real w h z) (d : Dir)
    (v : p.2<12) : total S (amount d p) ≤ if d=.east then 42 else 36 := by
  unfold amount
  rw [join]
  have m (up : Bool) (c : Nat) := limit (m:=c) (f:=arm d p up) S n
    (fun _ i _ j => uniqueArm s a i j)
  have e := Nat.add_le_add (m true (upper d p)) (m false (lower d p))
  apply Nat.le_trans e
  unfold upper lower
  split <;> omega

theorem totalCap (n : S.Nodup) (s : simple S) (a : ∀ z∈S, real w h z)
    (v : p.2<12) : total S (fun u => toll u p) ≤ 150 := by
  have t := cap n s a .east v
  have r := cap n s a .north v
  have l := cap n s a .rise v
  have e := cap n s a .fall v
  simp only [reduceCtorEq,ite_false,ite_true] at *
  unfold toll
  rw [join,join,join]
  omega
end Flex.Grid.Boundary
