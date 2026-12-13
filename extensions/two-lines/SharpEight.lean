import LayoutEight
import SharpSeven
open Relay Relay.Mark
namespace Threats.Eight
open Rules Correlation Band Intervals

def path8 (x : Int) (j : Nat) : List Square :=
  if j < 8 then pixels (fun i => (x+i,(j:Int)))
  else if j<10 then pixels (fun i => (x,(j:Int)-8+i))
  else if j<12 then pixels (fun i => (x+i,(j:Int)-10+i))
  else pixels (fun i => (x+i,(j:Int)-6-i))

/-- Eight horizontal rows, two vertical and four diagonal starts for
    each of six possible residues of the initial column. -/
def hints8 : List (List (Int × Nat)) :=
  [[(0,0),(0,12),(0,48),(0,84),(0,105),(0,66),(1,30),(0,2),(-1,89),(-1,89),(0,14),(0,56),(0,107),(0,10)],
   [(1,0),(0,12),(0,48),(0,84),(0,105),(1,66),(1,30),(0,2),(0,71),(0,71),(1,68),(0,14),(0,10),(0,92)],
   [(1,0),(1,12),(0,48),(0,84),(0,105),(1,66),(1,30),(0,2),(0,17),(0,17),(0,86),(1,68),(0,20),(0,6)],
   [(1,0),(1,12),(0,48),(0,84),(1,105),(1,66),(1,30),(0,2),(0,110),(0,110),(1,8),(0,86),(1,74),(1,32)],
   [(1,0),(1,12),(1,48),(0,84),(1,105),(1,66),(1,30),(1,2),(0,53),(0,53),(1,113),(1,8),(1,32),(1,50)],
   [(1,0),(1,12),(1,48),(0,84),(1,105),(1,66),(2,30),(1,2),(1,35),(1,35),(1,4),(1,38),(1,50),(1,107)]]

def test8 (x j : Nat) : Bool :=
  let e := ((hints8[x]?).getD [])[j]?.getD (0,0)
  match (book plan)[e.2]? with
  | none => false
  | some r => (support r).all fun p => decide (move 6 e.1 p ∈ path8 x j)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem tests8 : (List.range 6).all fun x => (List.range 14).all (test8 x) := by
  decide +kernel

theorem small8 (x j : Nat) (u : x < 6) (v : j < 14) :
    ∃ k, complete (shifted 6 plan k) (path8 x j) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp tests8 _ (List.mem_range.mpr u))
    _ (List.mem_range.mpr v)
  let e := ((hints8[x]?).getD [])[j]?.getD (0,0)
  unfold test8 at t
  dsimp only at t
  split at t
  · contradiction
  rename_i r m
  have rm : r ∈ book plan := List.mem_of_getElem? m
  refine ⟨e.1, liftR (move 6 e.1) r, List.mem_map.mpr ⟨_,rm,rfl⟩,?_⟩
  intro i hi
  rw [shiftSupport] at hi
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.all_eq_true.mp t p k)

def strip (g : List Square) := lines g ∧ ∀ i ∈ g, 0 ≤ i.2 ∧ i.2 < 8

theorem endpoints {f : Int → Square} (h : ∀ p ∈ pixels f, 0 ≤ p.2 ∧ p.2 < 8) :
    (0 ≤ (f 0).2 ∧ (f 0).2 < 8) ∧ (0 ≤ (f 6).2 ∧ (f 6).2 < 8) :=
  ⟨h _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩),
   h _ (List.mem_map.mpr ⟨6,List.mem_range.mpr (by decide),rfl⟩)⟩

theorem pathOf (g : List Square) (h : strip g) :
    ∃ x : Int, ∃ j : Nat, j<14 ∧ g=path8 x j := by
  rcases h with ⟨⟨x,y,d,hd,rfl⟩|⟨x,y,rfl⟩,g⟩
  · have b := endpoints g
    dsimp only at b
    rcases hd with rfl|rfl|rfl
    · let j := (y+6).toNat
      have a : 12 ≤ j := by unfold j;omega
      have e : (j:Int)-6=y := by unfold j;omega
      refine ⟨x,j,by unfold j;omega,?_⟩
      simp only [path8,show ¬j<8 by omega,show ¬j<10 by omega,show ¬j<12 by omega,ite_false,e]
      simp [Int.sub_eq_add_neg]
    · have e : y.toNat<8 := by omega
      exact ⟨x,y.toNat,by omega,by simp [path8,e,Int.toNat_of_nonneg (by omega : 0≤y)]⟩
    let j := (y+10).toNat
    have a : 10 ≤ j ∧ j<12 := by unfold j;omega
    have e : (j:Int)-10=y := by unfold j;omega
    refine ⟨x,j,by omega,?_⟩
    simp [path8,show ¬j<8 by omega,show ¬j<10 by omega,a.2,e]
  have b := endpoints g
  dsimp only at b
  let j := (y+8).toNat
  have a : 8 ≤ j ∧ j<10 := by unfold j;omega
  have e : (j:Int)-8=y := by unfold j;omega
  refine ⟨x,j,by omega,?_⟩
  simp [path8,show ¬j<8 by omega,a.2,e]

theorem reduce8 (x : Int) (j : Nat) :
    path8 x j = (path8 (↑((x%6).toNat)) j).map (move 6 (x/6)) := by
  have mod : 0 ≤ x%6 := by omega
  have e : x%6 + 6*(x/6) = x := by omega
  have a (i : Int) : x%6+i+6*(x/6)=x+i := by omega
  unfold path8
  repeat' split
  all_goals simp [pixels,List.map_map,Function.comp_def,move,Int.toNat_of_nonneg mod,a,e]

theorem eightSafe : Closed (loss strip) (Avoid (forbidden 6 plan)) := by
  refine ⟨start placement8,?_,sufficesClose (periodicClosed placement8)⟩
  rintro p h ⟨g,k,f⟩
  obtain ⟨x,j,u,rfl⟩ := pathOf g k
  obtain ⟨n,m⟩ := small8 (x%6).toNat j (by omega) u
  rw [reduce8] at f
  exact guarded m _ p h f


def secure : Board Square → Prop := Avoid (forbidden 6 plan)

theorem genuine : real strip secure := by
  refine ⟨eightSafe.empty,eightSafe.safe,?_⟩
  intro p hp x e
  obtain ⟨q,v,t⟩ := eightSafe.play p hp x e
  obtain ⟨r,k,h⟩ := realReply (p:=p) (r:=p) (fun _ => .inl rfl) t e
  refine ⟨r,?_,h⟩
  intro z d f
  apply v _ d
  intro i m
  rcases k i with a|a
  · simpa [a] using f i m
  exact False.elim ((f i m).1 a.2)

theorem sharpEight :
    (∃ I, real strip I ∧ separates I twoAxes) ∧
    ¬ (∃ I, Closed (loss strip) I ∧ separates I axes) := by
  refine ⟨⟨secure,genuine,resolution8⟩,?_⟩
  rintro ⟨I,c,s⟩
  apply bandLower (I:=I) _ s
  refine ⟨c.empty,?_,c.play⟩
  rintro p hp ⟨g,⟨k,r⟩,w⟩
  exact c.safe p hp ⟨_,⟨k,fun i hi => by have u := r i hi;omega⟩,w⟩

theorem noPairEight : ¬ fixed strip := by
  intro m
  exact sharpEight.2 (pairingSuffices m (fun g k => onAxis g k.1))

#print axioms eightSafe
#print axioms genuine
#print axioms sharpEight
#print axioms noPairEight
end Threats.Eight

