import Star
open Relay Relay.Mark
namespace Threats.Star
open Group Correlation Octet Band

def targetLength (u : Square) : Dir → Nat
  | .hori => 6
  | .vert => 7
  | .up => if u.1=1 then 9 else 7
  | .down => 7

def run (p : Square) (d : Dir) (n : Nat) :=
  (List.range n).map (fun i : Nat => walk p d i)
def mixed (v : List Square) := ∃ p d, v = run p d (targetLength (rep p) d)

def hints : List (List (Square × Nat)) :=
  [[((0,0),0),((0,0),2),((0,0),4),((1,-2),1)],
   [((1,0),6),((-1,3),5),((0,1),4),((1,-1),3)],
   [((1,0),0),((0,1),2),((1,3),4),((1,-1),3)],
   [((1,0),6),((0,1),2),((1,4),4),((2,-2),3)],
   [((1,0),0),((0,1),5),((1,2),4),((2,-2),3)],
   [((1,0),6),((0,1),5),((1,3),4),((1,-1),1)],
   [((1,0),0),((0,2),5),((1,1),4),((1,-1),1)],
   [((1,0),6),((0,2),5),((1,2),4),((1,0),3)]]

def hint (x y : Nat) (d : Dir) : Square × Nat :=
  let i : Nat := match d with
    | .hori => 0 | .vert => 1 | .up => 2 | .down => 3
  let row := (hints[2*x+y]?).getD []
  (row[i]?).getD ((0,0),0)

def check (x y : Nat) (d : Dir) : Bool :=
  let h := hint x y d
  match targets[h.2]? with
  | none => false
  | some f => f.all fun i => decide (locate h.1 i ∈ run (x,y) d (targetLength (x,y) d))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem sample :
    (List.range 4).all fun x => (List.range 2).all fun y => dirs.all (check x y) := by
  decide +kernel

theorem inside (x y : Nat) (d : Dir) (a : x < 4) (b : y < 2) :
    ∃ t f, member f ∧ ∀ i ∈ f, locate t i ∈ run (x,y) d (targetLength (x,y) d) := by
  have md : d ∈ dirs := by cases d <;> simp [dirs]
  have v := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp sample _ (List.mem_range.mpr a)) _ (List.mem_range.mpr b)) d md
  unfold check at v
  dsimp only at v
  split at v
  · contradiction
  rename_i f m
  exact ⟨(hint x y d).1,_,List.mem_of_getElem? m,
    fun i v' => of_decide_eq_true (List.all_eq_true.mp v i v')⟩

theorem cover (v : List Square) (m : mixed v) :
    ∃ t f, member f ∧ ∀ i ∈ f, locate t i ∈ v := by
  obtain ⟨p,d,rfl⟩ := m
  have a : 0 ≤ (rep p).1 ∧ (rep p).1 < 4 := by simp only [rep]; omega
  have b : 0 ≤ (rep p).2 ∧ (rep p).2 < 2 := by simp only [rep]; omega
  obtain ⟨t,f,g,h⟩ := inside (rep p).1.toNat (rep p).2.toNat d (by omega) (by omega)
  rw [Int.toNat_of_nonneg a.1,Int.toNat_of_nonneg b.1] at h
  refine ⟨((idx p).1+t.1,(idx p).2+t.2),f,g,?_⟩
  intro i k
  obtain ⟨j,l,y⟩ := List.mem_map.mp (h i k)
  refine List.mem_map.mpr ⟨j,l,?_⟩
  change walk (rep p) d j=locate t i at y
  have moved : walk p d j=shift (idx p) (walk (rep p) d j) := by
    conv => lhs; rw [← recompose p]
    cases d <;> apply Prod.ext <;> simp only [walk,shift] <;> omega
  rw [moved,y]
  apply Prod.ext <;> simp only [locate,shift] <;> omega

/-- All horizontal sixes, vertical sevens, descending sevens,
    ascending nines, and the other six of the eight ascending
    seven classes are defended in the same play. -/
theorem play : ∃ I, real mixed I := by
  have g : Defends (loss member) := ⟨_,setMatching goodBook⟩
  have z := assemble locate unique cover g
  apply noPass _ z
  rintro p q i ⟨v,m,k⟩
  exact ⟨v,m,fun t u => i _ (k t u)⟩

#print axioms cover
#print axioms play
end Threats.Star

