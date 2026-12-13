import Ordinary
namespace Flex.Grid
def width (n : Nat) := 6*n+1
def first (d : Dir) (p : Pt) : Pt :=
  match d with
  | .east => (6*p.1,p.2)
  | _ => (p.1,6*p.2)
def zone (m n : Nat) : Dir → List Pt
  | .east => box m (width n)
  | .north => box (width m) n
  | _ => box (width m-6) n
def stripe (m n : Nat) (d : Dir) : List Window :=
  (zone m n d).map (fun p => win d (first d p))
def aligned (m n : Nat) := stripe m n .east ++ stripe m n .north ++
    stripe m n .rise ++ stripe m n .fall
variable {m n : Nat} {z : Window}
theorem stripeNd (m n : Nat) (d : Dir) : (stripe m n d).Nodup := by
  apply ndMap
  · intro p q e
    cases d <;> cases p <;> cases q <;> simp [win,first] at e ⊢ <;> omega
  cases d <;> exact boxNd _ _

theorem slope {d : Dir} (u : z∈stripe m n d) : z.dir=d := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  cases d <;> rfl

theorem alignedNd (m n : Nat) : (aligned m n).Nodup := by
  simp only [aligned,List.nodup_append,stripeNd,true_and,List.mem_append]
  have dis {a b : Dir} {x y : Window} (h : x∈stripe m n a) (u : y∈stripe m n b)
      (t : a≠b) : x≠y := fun eq => t ((slope h).symm.trans ((congrArg Window.dir eq).trans (slope u)))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x a y b;exact dis a b (by decide)
  · rintro x (a|a) y b <;> exact dis a b (by decide)
  rintro x ((a|a)|a) y b <;> exact dis a b (by decide)

theorem inStripe {d : Dir} (u : z∈stripe m n d) :
    real (width m) (width n) z ∧ z.phase 6=0 := by
  obtain ⟨p,g,rfl⟩ := List.mem_map.mp u
  constructor
  · refine ⟨d,first d p,rfl,?_⟩
    intro i hi
    cases d <;> simp [zone,first,width,squareAt,inside] at * <;> omega
  cases d <;> simp [Window.phase,first,win]

end Flex.Grid
