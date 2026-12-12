import BridgeFour
open Relay Relay.Mark
namespace StripBook.Higher.Thin

/-- A seven can meet both outer blocks when the middle has fewer
    than six rows. The first six rows are numbered in increasing physical
    order. Both outside fragments are then read from the nearest seam. -/
def left (g : List Nat) := (g.filter fun i => decide (i < 24)).map (revRow 6)
def right (m : Nat) (g : List Nat) :=
  (g.filter fun i => decide (4*(6+m) ≤ i)).map (fun i => i-4*(6+m))
def inside (m : Nat) (g : List Nat) :=
  (g.filter fun i => decide (24 ≤ i ∧ i < 4*(6+m))).map (fun i => i-24)
def blocked (a : Face) (g : List Nat) :=
  (face a).any fun t => t.all fun i => g.contains i
def uncovered (m : Nat) (a b : Face) (g : List Nat) :=
  !(inside m g).isEmpty && !(blocked a (left g)) && !(blocked b (right m g))
def obligations (m : Nat) (a b : Face) : Family :=
  ((tile (6+m+6)).filter (uncovered m a b)).map (inside m)

theorem blockMono {a b : Face} {g : List Nat} (w : easier (face a) (face b) = true)
    (bad : blocked a g = true) : blocked b g = true := by
  obtain ⟨t,ht,z⟩ := List.any_eq_true.mp bad
  obtain ⟨r,hr,v⟩ := List.any_eq_true.mp (List.all_eq_true.mp w t ht)
  apply List.any_eq_true.mpr
  refine ⟨r,hr,List.all_eq_true.mpr ?_⟩
  intro i hi
  exact List.all_eq_true.mp z i (by simpa using List.all_eq_true.mp v i hi)

theorem project {m : Nat} {a b x y : Face} (l : easier (face a) (face x) = true)
    (r : easier (face b) (face y) = true) (w : Wins (obligations m a b)) :
    Wins (obligations m x y) := by
  obtain ⟨I,c⟩ := w
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,h⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
  obtain ⟨ht,ok⟩ := List.mem_filter.mp ht
  refine c.safe p hp ⟨_,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,?_⟩,rfl⟩,h⟩
  simp only [uncovered,Bool.and_eq_true,Bool.not_eq_true'] at ok ⊢
  refine ⟨⟨ok.1.1,?_⟩,?_⟩
  · cases e : blocked a (left t)
    · rfl
    have d := blockMono l e
    rw [ok.1.2] at d
    contradiction
  cases e : blocked b (right m t)
  · rfl
  have d := blockMono r e
  rw [ok.2] at d
  contradiction

def heights : List Nat := [1,2,3,4,5]
def pool (m : Nat) : List Face :=
  ([0,2,6,7,11,12,17,37,41] ++ (if m=4 then [42,43,45,60] else [])).map Short.entry

def substitutes (m : Nat) (u x : Face) :=
  easier (face u) (face x) && decide (m=4 → x=outer → u=outer)

def complete : Bool :=
  heights.all fun m => states.all fun u => (pool m).any (substitutes m u)

structure Row where
  m : Nat
  a : Face
  b : Face
  sample : Family
  data : List Nat

def decodeRow : List Nat → Row
  | m::i::j::k::xs => ⟨m,Short.entry i,Short.entry j,(xs.take k).map edge,xs.drop k⟩
  | _ => ⟨0,standard,standard,[],[]⟩
def casesDB := (readLines (include_str "thin.dat")).map decodeRow
def verify (r : Row) :=
  easier r.sample (obligations r.m r.a r.b) && Attack.confirms r.sample r.data
def sweep (db : List Row) :=
  heights.all fun m => (pool m).all fun a => (pool m).all fun b =>
    decide (m=4 ∧ a=outer ∧ b=outer) ||
    db.any fun r => decide (r.m=m ∧ r.a=a ∧ r.b=b)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
theorem tab : complete = true ∧ casesDB.all verify = true ∧ sweep casesDB = true := by native_decide

theorem classification {m : Nat} {a b : Face} (mh : m ∈ heights)
    (sa : a ∈ states) (sb : b ∈ states) (w : Wins (obligations m a b)) :
    m=4 ∧ a=outer ∧ b=outer := by
  have cover := List.all_eq_true.mp tab.1 m mh
  obtain ⟨x,px,wx⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover a sa)
  obtain ⟨y,py,wy⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover b sb)
  obtain ⟨lx,fx⟩ := Bool.and_eq_true_iff.mp wx
  obtain ⟨ly,fy⟩ := Bool.and_eq_true_iff.mp wy
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tab.2.2 _ mh) _ px) _ py
  rcases Bool.or_eq_true_iff.mp q with t|t
  · obtain ⟨e,g,h⟩ := of_decide_eq_true t
    exact ⟨e,of_decide_eq_true fx e g,of_decide_eq_true fy e h⟩
  obtain ⟨r,hr,key⟩ := List.any_eq_true.mp t
  obtain ⟨e,f,g⟩ := of_decide_eq_true key
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab.2.1 r hr)
  rw [e,f,g] at s
  exact False.elim (Attack.sound t (relax s (project lx ly w)))

theorem uniqueCase {m : Nat} {a b : Face} (mh : m ∈ heights)
    (sa : a ∈ states) (sb : b ∈ states) :
    Wins (obligations m a b) ↔ m=4 ∧ a=outer ∧ b=outer := by
  refine ⟨classification mh sa sb,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact relax (by native_decide : easier (obligations 4 outer outer) (doubleGoals 4 middle middle) = true) bridge

#print axioms uniqueCase
end StripBook.Higher.Thin

