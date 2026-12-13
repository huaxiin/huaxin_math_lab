import Breach
namespace Flex.Grid
open Board Patch.Plan
universe u
def area (m n : Nat) : Dir → List Pt
  | .east => box (m-6) n
  | .north => box m (n-6)
  | _ => box (m-6) (n-6)
def family (m n : Nat) (d : Dir) : List Window :=
  (area m n d).map (fun p => win d (p))
def collection (m n : Nat) := family m n .east ++ family m n .north ++
    family m n .rise ++ family m n .fall
variable {m n : Nat} {z : Window}
theorem familyNd (m n : Nat) (d : Dir) : (family m n d).Nodup := by
  apply ndMap
  · intro p q e
    cases d <;> cases p <;> cases q <;> simp [win] at e ⊢ <;> omega
  cases d <;> exact boxNd _ _

theorem codeDirection {d : Dir} (u : z∈family m n d) : z.dir=d := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  cases d <;> rfl

theorem collectionNd (m n : Nat) : (collection m n).Nodup := by
  simp only [collection,List.nodup_append,familyNd,true_and,List.mem_append]
  have dis {a b : Dir} {x y : Window} (h : x∈family m n a) (u : y∈family m n b)
      (t : a≠b) : x≠y := fun eq => t ((codeDirection h).symm.trans ((congrArg Window.dir eq).trans (codeDirection u)))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x a y b;exact dis a b (by decide)
  · rintro x (a|a) y b <;> exact dis a b (by decide)
  rintro x ((a|a)|a) y b <;> exact dis a b (by decide)


theorem genuine (r : z∈collection m n) : real m n z := by
  have step {d} (v : z∈family m n d) : real m n z := by
    obtain ⟨p,e,rfl⟩ := List.mem_map.mp v
    refine ⟨d,p,rfl,?_⟩
    intro i t
    cases d <;> simp [area,inside,squareAt] at * <;> omega
  simp only [collection,List.mem_append] at r
  rcases r with ((a|a)|a)|a <;> exact step a

theorem complete {d : Dir} {p : Pt} (e : fits m n d p) : win d p∈collection m n := by
  have i := e 0 (by decide)
  have j := e 6 (by decide)
  have f : win d p∈family m n d := by
    apply List.mem_map.mpr
    exact ⟨p,by cases d <;> simp [area,inside,squareAt] at * <;> omega,rfl⟩
  cases d <;> simp only [collection,List.mem_append] <;> grind only

def full (w h : Nat) := make w h (collection w h) (collectionNd w h)
theorem size (w h : Nat) : (full w h).E.length =
    (w-6)*h + w*(h-6) + 2*((w-6)*(h-6)) := by
  change (List.range (collection w h).length).length=_
  simp [collection,family,area,Nat.add_assoc,Nat.two_mul]

theorem exactCount (w h : Nat) (u : 6≤w) (v : 6≤h) :
    (full w h).E.length+18*(w+h)=4*(w*h)+72 := by
  have a : (w-6)*h+6*h=w*h := by rw [← Nat.add_mul,Nat.sub_add_cancel u]
  have b : w*(h-6)+w*6=w*h := by rw [← Nat.mul_add,Nat.sub_add_cancel v]
  have c : (w-6)*(h-6)+(w-6)*6=(w-6)*h := by
    rw [← Nat.mul_add,Nat.sub_add_cancel v]
  rw [size];omega

theorem fullScore {S : Type u} (A : (full m n).Plan S) (s : S)
    (b : A.B s=blank) (w : A.W s=blank) (u0 : 6≤m) (v : 6≤n) :
    A.score s = ((m*n:Int) - 72*(m+n)+288) := by
  have vc : (full m n).V.length=m*n := boxSize m n
  have ec := exactCount m n u0 v
  rw [Patch.Plan.score,Patch.Plan.left,b,w,Patch.fresh,vc]
  rw [← Int.natCast_mul]
  omega

/-- Many consecutive black moves with three possible replies on one play.
    Each comparison is between continuations of the position at that turn. -/
theorem manyChoices {S : Type u} (A : (full m n).Plan S) (s : S)
    (b : A.B s=blank) (w : A.W s=blank) (u0 : 6≤m) (v : 6≤n) {a : Nat}
    (test : 82*a+72*(m+n)<m*n+288+82) :
    ∃ t, A.RichPath s a t := by
  apply many
  rw [fullScore A s b w u0 v,← Int.natCast_mul]
  omega

theorem repeatedErrors {S : Type u} (A : (full m n).Plan S) (s : S)
    (b : A.B s=blank) (w : A.W s=blank) (u0 : 6≤m) (v : 6≤n)
    (F G : S → Pt → Pt) {a : Nat}
    (test : 656*a+72*(m+n)<m*n+288+656) :
    ∃ t, A.Series F G s a t := by
  apply deviations
  rw [fullScore A s b w u0 v,← Int.natCast_mul]
  omega
#print axioms complete
#print axioms genuine
#print axioms manyChoices
#print axioms repeatedErrors
end Flex.Grid
