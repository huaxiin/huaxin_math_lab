import Period
open Relay Relay.Mark
namespace Threats.Band
open Rules Correlation

def domino {X : Type} (x y : X) : Piece X :=
  let f := fun i : Bool => if i then y else x
  ⟨[x,y], doubleRules.map (liftR f)⟩

def pointMap (a b z u v w : Square) : E → Square
  | .a => a | .b => b | .c => z | .d => u | .e => v | .f => w

def cluster (a b z u v w : Square) : Piece Square :=
  ⟨[a,b,z,u,v,w], hook.map (liftR (pointMap a b z u v w))⟩

theorem domFit (x y : Square) (n : x≠y) :
    fit (domino x y) ∧ Ready (domino x y).rules := by
  constructor
  · intro r k i m
    obtain ⟨t,u,rfl⟩ := List.mem_map.mp k
    rw [shiftSupport] at m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    cases b <;> simp [domino]
  apply transfer doubleReady
  intro a b
  cases a <;> cases b <;> simp [n,Ne.symm n]

theorem clusterFit (a b z u v w : Square) (n : [a,b,z,u,v,w].Nodup) :
    fit (cluster a b z u v w) ∧ Ready (cluster a b z u v w).rules := by
  constructor
  · intro r k i m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp k
    rw [shiftSupport] at m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    cases j <;> simp [cluster,pointMap]
  apply transfer hookReady
  have mem (i : E) : i ∈ allE := by cases i <;> simp [allE]
  intro i j e
  exact residuesUnique (l:=allE) (f:=pointMap a b z u v w) n i j (mem i) (mem j) e

def charts : List (Piece Square) :=
  [domino (0,0) (1,0),
   cluster (0,1) (1,1) (0,2) (0,4) (-1,3) (-3,1),
   cluster (0,5) (1,5) (1,6) (-1,4) (1,2) (3,0),
   cluster (1,4) (3,4) (2,3) (4,1) (4,5) (4,0),
   cluster (2,2) (3,2) (3,1) (1,3) (3,5) (4,6),
   domino (2,6) (3,6),
   cluster (3,3) (5,3) (4,2) (2,4) (2,0) (2,5)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32768 in
theorem placement : Layout 5 charts := by
  constructor
  · decide
  · decide +kernel
  intro c h
  simp [charts] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact domFit _ _ (by decide +kernel) |
    exact clusterFit _ _ _ _ _ _ (by decide +kernel)

def dirs : List Dir := [.hori,.vert,.up,.down]

def along (xs : List Square) (i : Square) (d : Dir) (j : Square) (e : Dir) :=
  xs.all fun p => (coord d p == coord d i || coord e p == coord e j)

def viewTest (r : Rule Square) : Bool :=
  let xs := support r
  let i := xs.headD (0,0)
  dirs.any fun d => xs.any fun j => dirs.any fun e => along xs i d j e

theorem viewYes (r : Rule Square) (h : viewTest r) : two r := by
  unfold viewTest at h
  simp only [List.any_eq_true] at h
  obtain ⟨d,_,j,_,e,_,z⟩ := h
  refine ⟨_,⟨d,e,coord d ((support r).headD (0,0)),coord e j,rfl⟩,?_⟩
  intro i m
  simpa using List.all_eq_true.mp z i m

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
theorem visibleByTwo : (book charts).all viewTest := by decide +kernel

theorem resolution : separates (Avoid (forbidden 5 charts)) twoAxes :=
  observable (fun r m => viewYes r (List.all_eq_true.mp visibleByTwo r m))

#print axioms placement
#print axioms resolution
end Threats.Band

