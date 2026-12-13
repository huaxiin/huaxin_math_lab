import Layout
import Fan
open Relay Relay.Mark
namespace Threats.Eight
open Rules Correlation Band

def forked (a b z u v w : Square) : Piece Square :=
  ⟨[a,b,z,u,v,w], fan.map (liftR (pointMap a b z u v w))⟩

theorem forkedFit (a b z u v w : Square) (n : [a,b,z,u,v,w].Nodup) :
    fit (forked a b z u v w) ∧ Ready (forked a b z u v w).rules := by
  constructor
  · intro r k i m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp k
    rw [shiftSupport] at m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    cases j <;> simp [forked,pointMap]
  apply transfer fanReady
  have mem (i : E) : i ∈ allE := by cases i <;> simp [allE]
  intro i j e
  exact residuesUnique (l:=allE) (f:=pointMap a b z u v w) n i j (mem i) (mem j) e

def plan : List (Piece Square) :=
  [domino (0,0) (1,0),
   domino (3,7) (4,7),
   domino (-1,0) (0,1),
   domino (2,7) (3,6),
   domino (-1,2) (1,4),
   domino (2,5) (4,3),
   cluster (1,1) (2,1) (2,2) (4,4) (2,6) (8,0),
   cluster (-2,6) (-1,6) (-1,5) (1,3) (-1,1) (5,7),
   cluster (3,2) (4,2) (4,1) (2,3) (4,5) (6,7),
   cluster (0,5) (1,5) (1,6) (-1,4) (1,2) (3,0),
   forked (5,3) (6,3) (6,4) (3,1) (6,2) (1,7),
   forked (2,4) (3,4) (3,3) (0,6) (3,5) (-2,0)]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 32768 in
theorem placement8 : Layout 6 plan := by
  constructor
  · decide
  · decide +kernel
  intro c h
  simp [plan] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact domFit _ _ (by decide +kernel)
  · exact domFit _ _ (by decide +kernel)
  · exact domFit _ _ (by decide +kernel)
  · exact domFit _ _ (by decide +kernel)
  · exact domFit _ _ (by decide +kernel)
  · exact domFit _ _ (by decide +kernel)
  · exact clusterFit _ _ _ _ _ _ (by decide +kernel)
  · exact clusterFit _ _ _ _ _ _ (by decide +kernel)
  · exact clusterFit _ _ _ _ _ _ (by decide +kernel)
  · exact clusterFit _ _ _ _ _ _ (by decide +kernel)
  · exact forkedFit _ _ _ _ _ _ (by decide +kernel)
  · exact forkedFit _ _ _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 32768 in
theorem visible8 : (book plan).all viewTest := by decide +kernel

theorem resolution8 : separates (Avoid (forbidden 6 plan)) twoAxes :=
  observable (fun r m => viewYes r (List.all_eq_true.mp visible8 r m))

#print axioms placement8
#print axioms resolution8
end Threats.Eight

