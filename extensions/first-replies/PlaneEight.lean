import Mosaic
import SharpSeven
open Relay Relay.Mark
namespace Threats.Octet
open Rules Correlation Band

/-- A witness is a period shift and a rule index, in the order H,V,+,-.
    The index and the shift are only hints. Every inclusion is proved. -/
def selectors : List (List (Square × Nat)) :=
  [[((0,0),78),((0,0),65),((0,0),80),((1,-1),86)],
   [((0,0),23),((0,0),65),((0,0),62),((0,-1),41)],
   [((0,0),38),((0,1),65),((0,0),101),((0,-1),107)],
   [((0,0),59),((0,1),65),((0,1),26),((0,0),57)],
   [((1,0),2),((0,1),65),((0,1),18),((1,-1),0)],
   [((0,0),99),((0,1),65),((0,1),36),((1,-1),8)],
   [((1,0),78),((0,1),83),((0,0),36),((0,-1),41)],
   [((0,0),23),((0,1),83),((1,1),80),((0,-1),107)],
   [((0,0),38),((0,1),83),((1,1),62),((1,-1),57)],
   [((1,0),59),((0,1),83),((0,0),101),((1,-1),0)],
   [((1,0),2),((0,1),83),((0,1),26),((1,-1),8)],
   [((0,0),99),((0,1),83),((0,1),18),((1,0),86)],
   [((1,0),78),((0,1),20),((0,0),18),((0,-1),107)],
   [((0,0),23),((0,1),20),((0,0),36),((1,-1),57)],
   [((0,0),38),((0,1),20),((1,1),80),((1,-1),0)],
   [((1,0),59),((0,1),20),((1,1),62),((1,-1),8)],
   [((1,0),2),((0,1),20),((0,0),101),((1,0),86)],
   [((0,0),99),((0,1),20),((0,1),26),((0,0),41)],
   [((1,0),78),((0,0),44),((1,1),26),((1,-1),57)],
   [((1,0),23),((0,0),44),((1,1),18),((1,-1),0)],
   [((0,0),38),((0,0),44),((0,0),36),((1,-1),8)],
   [((1,0),59),((0,1),44),((1,1),80),((1,0),86)],
   [((1,0),2),((0,1),44),((1,1),62),((0,0),41)],
   [((0,0),99),((0,1),44),((1,1),101),((0,0),107)],
   [((1,0),78),((0,0),104),((1,0),101),((1,-1),0)],
   [((1,0),23),((0,0),104),((1,1),26),((1,-1),8)],
   [((1,0),38),((0,0),104),((1,1),18),((1,0),86)],
   [((1,0),59),((0,0),104),((1,1),36),((1,-1),41)],
   [((1,0),2),((0,0),104),((1,1),80),((1,-1),107)],
   [((1,0),99),((0,1),104),((1,1),62),((1,0),57)],
   [((1,0),78),((1,0),5),((1,0),62),((1,-1),8)],
   [((1,0),23),((1,0),5),((1,0),101),((1,0),86)],
   [((1,0),38),((1,0),5),((1,1),26),((1,-1),41)],
   [((1,0),59),((1,0),5),((1,1),18),((1,-1),107)],
   [((1,0),2),((1,0),5),((1,1),36),((1,0),57)],
   [((1,0),99),((1,1),5),((1,1),80),((1,0),0)]]

def pick (x y : Nat) (d : Dir) : Square × Nat :=
  let j : Nat := match d with
    | .hori => 0 | .vert => 1 | .up => 2 | .down => 3
  let line := (selectors[6*x+y]?).getD []
  (line[j]?).getD ((0,0),0)

def test (x y : Nat) (d : Dir) : Bool :=
  let e := pick x y d
  match (book mosaic)[e.2]? with
  | none => false
  | some r => (support r).all fun p => decide (slide e.1 p ∈ run8 (x,y) d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem validated :
    (List.range 6).all fun x => (List.range 6).all fun y => dirs.all (test x y) := by
  decide +kernel

theorem squareOK (x y : Nat) (d : Dir) (hx : x < 6) (hy : y < 6) :
    ∃ k, complete (relocated mosaic k) (run8 (x,y) d) := by
  have md : d ∈ dirs := by cases d <;> simp [dirs]
  have t := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp validated _ (List.mem_range.mpr hx)) _ (List.mem_range.mpr hy)) d md
  unfold test at t
  dsimp only at t
  split at t
  · contradiction
  rename_i r m
  have rm : r ∈ book mosaic := List.mem_of_getElem? m
  refine ⟨(pick x y d).1,liftR (slide (pick x y d).1) r,List.mem_map.mpr ⟨_,rm,rfl⟩,?_⟩
  intro i hi
  rw [shiftSupport] at hi
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.all_eq_true.mp t p k)

def strategy : Board Square → Prop := Avoid (banned mosaic)

theorem defends : Closed (loss windows) strategy := by
  refine ⟨emptyBoard placed,?_,sufficesClose (planeClosed placed)⟩
  rintro p h ⟨_,⟨q,d,rfl⟩,f⟩
  have u : 0 ≤ q.1%6 := by omega
  have v : 0 ≤ q.2%6 := by omega
  obtain ⟨n,m⟩ := squareOK (q.1%6).toNat (q.2%6).toNat d (by omega) (by omega)
  rw [Int.toNat_of_nonneg u,Int.toNat_of_nonneg v] at m
  rw [reduce] at f
  exact guardedPlane m _ p h f

theorem playEight : real windows strategy := by
  refine ⟨defends.empty,defends.safe,?_⟩
  intro p hp x e
  obtain ⟨q,v,t⟩ := defends.play p hp x e
  obtain ⟨r,k,h⟩ := realReply (p:=p) (r:=p) (fun _ => .inl rfl) t e
  refine ⟨r,?_,h⟩
  intro z d f
  apply v _ d
  intro i m
  rcases k i with a|a
  · simpa [a] using f i m
  exact False.elim ((f i m).1 a.2)

theorem planeEight : ∃ I, real windows I ∧ separates I twoAxes :=
  ⟨strategy,playEight,splits⟩

#print axioms validated
#print axioms playEight
#print axioms planeEight
end Threats.Octet

