import Border
noncomputable section
open Classical
namespace Flex.Grid.Boundary
open Board Window
variable {u v : Window} {p : Pt} {i j : Nat} {w h : Nat} {S : List Window}

theorem uniquePart (u : Window) (p : Pt) : toll u p=amount u.dir p u := by
  obtain ⟨d,k,a⟩ := u
  cases d <;> simp [toll,amount,arm]

theorem ceiling (a : real w 12 u) (d : u.dir≠.east) : u.lo+6 < 12 := by
  have h := (onLine a 6 (Nat.le_refl _)).2.2
  have m := index u 6
  cases q : u.dir <;> simp [q,axis] at m d <;> omega

def tariff (u : Window) (i : Nat) :=
  if u.dir=.east then (if i<6 then 42 else 0)
  else if i=0 then 36*(1-u.lo/6)
  else if i=6 then 36*((u.lo+6)/6)
  else 36

theorem paid (g : real w 12 u) (n : i≤6) : toll u (u.point i) = tariff u i := by
  rw [uniquePart]
  have e := (onLine g i n).1
  simp only [amount,upper,lower,arm,e,index,true_and,ite_true,Bool.false_eq_true,ite_false]
  by_cases t : u.dir=.east
  · simp [tariff,t]
  have h : (u.point i).2 = u.lo+i := by
    have m := index u i
    cases q : u.dir <;> simp [q,axis] at t m <;> exact m
  have f := ceiling g t
  simp only [tariff,t,ite_false,h]
  repeat' first | omega | split

theorem bill (g : real w 12 u) : total u.seats (toll u) = 252 := by
  have ids : List.range 7=[0,1,2,3,4,5,6] := by decide
  have eq : u.seats.map (toll u) = (List.range 7).map (tariff u) := by
    unfold seats
    rw [List.map_map]
    exact List.map_congr_left fun i h => paid g (Nat.le_of_lt_succ (List.mem_range.mp h))
  unfold total
  rw [eq,ids]
  by_cases e : u.dir=.east
  · simp [tariff,e]
  have f := ceiling g e
  simp [tariff,e]
  omega

theorem sixLines (g : real w 12 u) {V : List Pt}
    (q : ∀ p, u.covers 6 p → p∈V) : 252 ≤ total V (toll u) := by
  have distinct : u.seats.Nodup := by
    apply ndMap _ _ List.nodup_range
    intro x y a
    have h := index u x;rw [a,index] at h
    omega
  have incl : u.seats ⊆ V := by
    intro z v
    obtain ⟨i,f,rfl⟩ := List.mem_map.mp v
    exact q _ (onLine g i (Nat.le_of_lt_succ (List.mem_range.mp f))).1
  rw [← bill g]
  exact few distinct incl _

/-- On every subset of a 12-row strip (with holes allowed in the region
    but not within its selected sevens), the single-family count cannot
    contradict the 8 versus 5 budget. -/
theorem barrier (n : S.Nodup) (s : simple S) (g : ∀ u∈S, real w 12 u)
    (V : List Pt) (h : ∀ p∈V, p.2<12)
    (inside0 : ∀ u∈S, ∀ p, u.covers 6 p → p∈V) :
    42*S.length ≤ 25*V.length ∧ 8*S.length ≤ 5*V.length := by
  have lower0 (l : List Window) (m : l ⊆ S) :
      252*l.length ≤ total l (fun z => total V (toll z)) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have e : a∈S := m List.mem_cons_self
      have f := sixLines (g a e) (inside0 a e)
      have t := ih (fun {_} v => m (List.mem_cons_of_mem _ v))
      rw [List.length_cons,t1]
      omega
  have upper0 (l : List Pt) (m : l⊆V) :
      total l (fun p => total S (fun u => toll u p)) ≤ 150*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have f := totalCap n s g (h a (m List.mem_cons_self))
      have t := ih (fun {_} v => m (List.mem_cons_of_mem _ v))
      rw [List.length_cons,t1]
      omega
  have b := lower0 S (fun {_} u => u)
  rw [exchange S V toll] at b
  have a := upper0 V (fun {_} u => u)
  omega
#print axioms barrier
end Flex.Grid.Boundary
