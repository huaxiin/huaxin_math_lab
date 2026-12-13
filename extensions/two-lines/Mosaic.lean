import Lattice
open Relay Relay.Mark
namespace Threats.Octet
open Rules Correlation Band
def mosaic : List (Piece Square) :=
  [cluster (0,4) (-1,5) (-1,4) (1,4) (-1,6) (0,5),
   cluster (2,0) (3,1) (2,1) (2,-1) (4,1) (3,0),
   Eight.forked (3,2) (4,3) (5,2) (4,2) (3,4) (3,3),
   Eight.forked (0,3) (1,2) (2,3) (1,3) (0,1) (0,2),
   Eight.forked (0,0) (1,0) (1,1) (2,2) (1,-1) (-1,1),
   Eight.forked (3,5) (4,5) (4,6) (2,4) (4,4) (5,3)]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 32768 in
theorem placed : Plane mosaic := by
  constructor
  · decide +kernel
  intro c h
  simp [mosaic] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact clusterFit _ _ _ _ _ _ (by decide +kernel)
  · exact clusterFit _ _ _ _ _ _ (by decide +kernel)
  · exact Eight.forkedFit _ _ _ _ _ _ (by decide +kernel)
  · exact Eight.forkedFit _ _ _ _ _ _ (by decide +kernel)
  · exact Eight.forkedFit _ _ _ _ _ _ (by decide +kernel)
  · exact Eight.forkedFit _ _ _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 32768 in
theorem visibleAll : (book mosaic).all viewTest := by decide +kernel

theorem splits : separates (Avoid (banned mosaic)) twoAxes :=
  visiblePlane (fun r m => viewYes r (List.all_eq_true.mp visibleAll r m))

def walk (p : Square) (d : Dir) (i : Int) : Square :=
  match d with
  | .hori => (p.1+i,p.2)
  | .vert => (p.1,p.2+i)
  | .up => (p.1+i,p.2+i)
  | .down => (p.1+i,p.2-i)

def run8 (p : Square) (d : Dir) := (List.range 8).map fun (i : Nat) => walk p d i

def windows (g : List Square) := ∃ p d, g = run8 p d

theorem reduce (p : Square) (d : Dir) :
    run8 p d = (run8 (key p) d).map (slide (p.1/6,p.2/6)) := by
  unfold run8
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  cases d <;> apply Prod.ext <;> simp only [Function.comp_apply,walk,slide,key] <;> omega

theorem locate {p q : Square} {d : Dir} (h : p ∈ run8 q d) :
    ∃ i : Int, 0 ≤ i ∧ i < 8 ∧ p = walk q d i := by
  obtain ⟨i,w,e⟩ := List.mem_map.mp h
  have r := List.mem_range.mp w
  exact ⟨i,by omega,by omega,e.symm⟩

#print axioms placed
#print axioms splits
end Threats.Octet

