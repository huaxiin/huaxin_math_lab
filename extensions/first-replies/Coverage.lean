import Layout
open Relay Relay.Mark
namespace Threats.Band
open Rules Correlation

def road (x : Int) (j : Nat) : List Square :=
  if j < 7 then pixels (fun i => (x+i,(j:Int)))
  else if j=7 then pixels (fun i => (x,i))
  else if j=8 then pixels (fun i => (x+i,i))
  else pixels (fun i => (x+i,6-i))

/-- All 50 translation classes.  The entries are just witnesses,
    giving a shift and the index of an actual local constraint. -/
def hints : List (List (Int × Nat)) :=
  [[(0,0),(0,2),(0,56),(0,76),(0,38),(0,20),(0,74),(0,4),(1,22),(0,78)],
   [(1,0),(1,2),(0,56),(0,76),(0,38),(1,20),(0,74),(0,25),(1,10),(1,7)],
   [(1,0),(1,2),(0,56),(0,76),(1,38),(1,20),(0,74),(0,84),(0,81),(1,28)],
   [(1,0),(1,2),(1,56),(0,76),(1,38),(1,20),(1,74),(0,61),(1,64),(1,58)],
   [(1,0),(1,2),(1,56),(1,76),(1,38),(1,20),(1,74),(0,46),(1,43),(1,40)]]

def testRoad (x j : Nat) : Bool :=
  let e := ((hints[x]?).getD [])[j]?.getD (0,0)
  match (book charts)[e.2]? with
  | none => false
  | some r => (support r).all fun p => decide (move 5 e.1 p ∈ road x j)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem tests : (List.range 5).all fun x => (List.range 10).all (testRoad x) := by
  decide +kernel

theorem smallRoad (x j : Nat) (u : x < 5) (v : j < 10) :
    ∃ k, complete (shifted 5 charts k) (road x j) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp tests _ (List.mem_range.mpr u))
    _ (List.mem_range.mpr v)
  let e := ((hints[x]?).getD [])[j]?.getD (0,0)
  unfold testRoad at t
  dsimp only at t
  split at t
  · contradiction
  rename_i r m
  have rm : r ∈ book charts := List.mem_of_getElem? m
  refine ⟨e.1, liftR (move 5 e.1) r, List.mem_map.mpr ⟨_,rm,rfl⟩,?_⟩
  intro i hi
  rw [shiftSupport] at hi
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.all_eq_true.mp t p k)

def band (g : List Square) := lines g ∧ ∀ i ∈ g, 0 ≤ i.2 ∧ i.2 < 7

theorem endPixels {f : Int → Square} (h : ∀ p ∈ pixels f, 0 ≤ p.2 ∧ p.2 < 7) :
    (0 ≤ (f 0).2 ∧ (f 0).2 < 7) ∧ (0 ≤ (f 6).2 ∧ (f 6).2 < 7) :=
  ⟨h _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩),
   h _ (List.mem_map.mpr ⟨6,List.mem_range.mpr (by decide),rfl⟩)⟩

theorem roadForm (g : List Square) (h : band g) :
    ∃ x : Int, ∃ j : Nat, j<10 ∧ g=road x j := by
  rcases h with ⟨⟨x,y,d,hd,rfl⟩|⟨x,y,rfl⟩,g⟩
  · have b := endPixels g
    dsimp only at b
    rcases hd with rfl|rfl|rfl
    · have e : y=6 := by omega
      subst y
      exact ⟨x,9,by decide,by simp [road,Int.sub_eq_add_neg]⟩
    · have e : y.toNat<7 := by omega
      exact ⟨x,y.toNat,by omega,by simp [road,e,Int.toNat_of_nonneg (by omega : 0≤y)]⟩
    have e : y=0 := by omega
    subst y
    exact ⟨x,8,by decide,by simp [road]⟩
  have b := endPixels g
  dsimp only at b
  have e : y=0 := by omega
  subst y
  exact ⟨x,7,by decide,by simp [road]⟩

theorem reduceRoad (x : Int) (j : Nat) :
    road x j = (road (↑((x%5).toNat)) j).map (move 5 (x/5)) := by
  have mod : 0 ≤ x%5 := by omega
  have e : x%5 + 5*(x/5) = x := by omega
  have a (i : Int) : x%5+i+5*(x/5)=x+i := by omega
  unfold road
  repeat' split
  all_goals simp [pixels,List.map_map,Function.comp_def,move,Int.toNat_of_nonneg mod,a,e]

theorem sevenSafe : Closed (loss band) (Avoid (forbidden 5 charts)) := by
  refine ⟨start placement,?_,sufficesClose (periodicClosed placement)⟩
  rintro p h ⟨g,k,f⟩
  obtain ⟨x,j,u,rfl⟩ := roadForm g k
  obtain ⟨n,m⟩ := smallRoad (x%5).toNat j (by omega) u
  rw [reduceRoad] at f
  exact guarded m _ p h f

#print axioms sevenSafe
end Threats.Band

