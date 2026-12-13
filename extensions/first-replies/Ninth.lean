import AnyTable
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet Program
variable {I : Board Square → Prop} {M : Square → Prop} {p : Square → Square}
variable {Z : Square → Square → Prop}

theorem allNinth (u : Closed (loss lines) I) (v : conforms I M p Z)
    (w : ∀ y, Z y y ∧ Z y (p y)) (ord : ∀ A, axes A → orderable M p Z A)
    (a b : Int) (m n : Nat) :
    (m:Int)*n ≤ 9*flexible M a b m n + 12*((m:Int)+n) := by
  let V := fun d => value false (localTip p M d) d
  have ok (d) := lineLoad u v w ord d
  have r (x : Square) : 2≤18*flag (¬M x)+delta .hori (V .hori) x+
      delta .vert (V .vert) x+delta .up (V .up) x+delta .down (V .down) x := by
    have all (d : Dir) : 0≤6*flag (localTip p M d x)-2+delta d (V d) x := by
      have e := Int.le_trans (nonnegCost _ _ _ _) (localCost u (ok d) false x)
      unfold delta V
      omega
    have := all .hori
    have := all .vert
    have := all .up
    have := all .down
    have := tipCapacity p M x
    omega
  have z := boxMono a b m n (f:=fun _ => 2) r
  rw [boxConst] at z
  simp only [boxAdd,boxScale] at z
  have lim (d : Dir) (x) : 0≤V d x ∧ V d x≤8 := valueLim u (ok d) false x
  have := horizontal a b m n _ (lim .hori)
  have := vertical a b m n _ (lim .vert)
  have := rising a b m n _ (lim .up)
  have := falling a b m n _ (lim .down)
  unfold flexible
  omega

theorem lineNinth (u : Closed (loss lines) I) {q : Table} (v : committed I M q true)
    (j : oneToOne q M) (a b : Int) (m n : Nat) :
    (m:Int)*n ≤ 9*flexible M a b m n + 12*((m:Int)+n) :=
  allNinth u (obey v) (fun y => ⟨rfl,q.inline y⟩) (weakOrder q M j) a b m n

theorem segmentNinth (u : Closed (loss lines) I) (v : conforms I M p (Program.segment p))
    (j : ∀ x, M x → ∀ y, M y → p x=p y → x=y) (a b : Int) (m n : Nat) :
    (m:Int)*n ≤ 9*flexible M a b m n + 12*((m:Int)+n) :=
  allNinth u v (segmentLegal p).1 (fun _ h => sortPartial (segmentLegal p) j h) a b m n

#print axioms lineNinth
#print axioms segmentNinth
end Threats.Density

