import Obstruction
import Chain
open Relay Relay.Mark
namespace StripBook.Higher

def range5 : List Nat := [2,3,4,5,6]
def menu : List Face :=
  range5.flatMap fun a => range5.flatMap fun b =>
    range5.flatMap fun c => range5.flatMap fun d =>
      [⟨a,b,c,d,false,false⟩,⟨a,b,c,d,true,false⟩,⟨a,b,c,d,false,true⟩,⟨a,b,c,d,true,true⟩]

theorem listed {u : Face} (ok : u.ok) : u ∈ menu := by
  obtain ⟨a,b,c,d,l,r⟩ := u
  have in5 (x) (h : 2 ≤ x ∧ x ≤ 6) : x ∈ range5 := by simp [range5];omega
  refine List.mem_flatMap.mpr ⟨a,in5 _ (ok 0 (by decide)),?_⟩
  refine List.mem_flatMap.mpr ⟨b,in5 _ (ok 1 (by decide)),?_⟩
  refine List.mem_flatMap.mpr ⟨c,in5 _ (ok 2 (by decide)),?_⟩
  refine List.mem_flatMap.mpr ⟨d,in5 _ (ok 3 (by decide)),?_⟩
  cases l <;> cases r <;> simp

def easier (F G : Family) :=
  F.all fun g => G.any fun u => u.all fun i => g.contains i
theorem relax {F G : Family} (h : easier F G = true) (w : Wins G) : Wins F := by
  obtain ⟨I,c⟩ := w
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  obtain ⟨u,hu,k⟩ := List.any_eq_true.mp (List.all_eq_true.mp h g hg)
  exact c.safe p hp ⟨u,hu,fun i hi => t i (by simpa using List.all_eq_true.mp k i hi)⟩

def excludes (u : Face) :=
  Black.rawData.any (fun r => easier (Black.grid (Black.decode r)) (tile 4 ++ face u))

theorem cannotExclude {u : Face} {n : Nat} (l : 4 ≤ n) (w : Wins (tile n ++ face u)) :
    excludes u = false := by
  have small : Wins (tile 4 ++ face u) := by
    obtain ⟨I,c⟩ := w
    refine ⟨I,c.empty,?_,c.play⟩
    rintro p hp ⟨g,hg,k⟩
    exact c.safe p hp ⟨g,List.mem_append.mpr ((List.mem_append.mp hg).imp_left (subTile l)),k⟩
  cases h : excludes u
  · rfl
  obtain ⟨r,hr,k⟩ := List.any_eq_true.mp h
  exact False.elim (Black.lost hr (relax k small))

def survivors := menu.filter (fun u => !(excludes u) && !(excludes u.bar))
def states := (readLines (include_str "states.dat")).map Black.decode

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem enumeration : survivors = states := by native_decide

theorem survives {u : Face} (ok : u.ok) {m n : Nat} (a : 4 ≤ m) (b : 4 ≤ n)
    (l : Wins (tile m ++ face u)) (r : Wins (tile n ++ face u.bar)) : u ∈ states := by
  rw [← enumeration]
  exact List.mem_filter.mpr ⟨listed ok,by simp [cannotExclude a l,cannotExclude b r]⟩

def equivalent (u v : Face) : Bool :=
  decide (u=v) || decide (u=v.mirror) || decide (u=v.bar) || decide (u=v.bar.mirror)
def horiz (u v : Face) : Bool := decide (u=v) || decide (u=v.mirror)
def reps (eq : Face → Face → Bool) :=
  states.foldl (fun l x => if l.any (eq x) then l else x::l) ([] : List Face)
def complete (eq : Face → Face → Bool) :=
  states.all fun x => (reps eq).any (eq x)
def counts := menu.length = 2500 ∧ states.length = 66 ∧ (reps horiz).length = 35 ∧
    (reps equivalent).length = 18 ∧ complete horiz = true ∧ complete equivalent = true
theorem number : counts := by unfold counts; native_decide

theorem guardFromClosed {I : Region} {u : Face} {n : Nat}
    (c : Closed (bad (tile n)) I) (h : protects I u) : Wins (tile n ++ face u) := by
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  rcases List.mem_append.mp hg with k|k
  · exact c.safe _ hp ⟨g,k,t⟩
  exact h _ hp ⟨g,k,t⟩

theorem finiteLabels {I J : Region} {m n : Nat} (a : 6 ≤ m) (b : 6 ≤ n)
    (ci : Closed (bad (tile m)) I) (cj : Closed (bad (tile n)) J) :
    separate I J ↔ ∃ u ∈ states, u.ok ∧ protects I u ∧ protects J u.bar := by
  rw [classify (everySingle ci) (everySingle cj)]
  constructor
  · rintro ⟨u,v,l,r⟩
    exact ⟨u,survives v (by omega : 4 ≤ m) (by omega : 4 ≤ n)
      (guardFromClosed ci l) (guardFromClosed cj r),v,l,r⟩
  rintro ⟨u,_,t⟩
  exact ⟨u,t⟩

#print axioms finiteLabels
#print axioms number
end StripBook.Higher

