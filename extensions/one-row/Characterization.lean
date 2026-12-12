import Center
open Relay Relay.Mark
namespace StripBook.Higher.Jagged

def whole (m : Nat) := (tile m).map bump
def RowModel (m n : Nat) : Prop :=
  ∃ F G H, Wins (whole m++F) ∧ Wins (whole n++G) ∧ Wins H ∧ CoversRow F G H

theorem substEnd {F G : Family} {m : Nat} (w : Wins (whole m++F)) (r : lower G F) :
    Wins (whole m++G) := relax ((lower.refl (whole m)).merge r) w

theorem firstFive {m : Nat} (hm : 5 ≤ m) {F : Family} (w : Wins (whole m++F)) :
    Wins (localTile++F) := by
  have u : lower localTile (whole m) := by
    apply lower.iff.mpr
    intro g hg
    obtain ⟨l,k,rfl⟩ := List.mem_map.mp hg
    exact ⟨bump l,List.mem_map.mpr ⟨l,subTile hm k,rfl⟩,fun _ v => v⟩
  exact relax (u.merge (lower.refl F)) w

theorem unmirror (i : Nat) : mirrorCell (mirrorCell i) = i := by
  unfold mirrorCell lr
  split <;> split <;> omega

theorem injectMirror (i j : Nat) (e : mirrorCell i = mirrorCell j) : i = j := by
  rw [←unmirror i,←unmirror j,e]

theorem raw {m : Nat} {p : Board Nat} : bad (whole m) p ↔ bad (tile m) (fun i => p (i+1)) := by
  constructor
  · rintro ⟨g,h,k⟩
    obtain ⟨l,v,rfl⟩ := List.mem_map.mp h
    exact ⟨l,v,fun i hi => k _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩
  rintro ⟨g,h,k⟩
  refine ⟨_,List.mem_map.mpr ⟨g,h,rfl⟩,?_⟩
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  exact k _ ht

theorem mirrorWhole {m : Nat} {p : Board Nat} (w : bad (whole m) (p ∘ mirrorCell)) :
    bad (whole m) p := by
  rw [raw] at w ⊢
  apply flipHorizontal
  simpa [Function.comp_def,mirrorCell,Nat.add_comm] using w

def turn (F : Family) := F.map fun g => g.map mirrorCell

theorem turnWin {m : Nat} {F : Family} (w : Wins (whole m ++ turn F)) :
    Wins (whole m ++ F) := by
  refine restrict mirrorCell injectMirror ?_ w
  rintro p ⟨g,h,k⟩
  rcases List.mem_append.mp h with a|a
  · obtain ⟨u,r,t⟩ := mirrorWhole (m:=m) (p:=p) ⟨g,a,k⟩
    exact ⟨u,List.mem_append.mpr (.inl r),t⟩
  refine ⟨g.map mirrorCell,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,a,rfl⟩)),?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact k _ hj

theorem fromRowModel {m n : Nat} (hm : 6 ≤ m) (hn : 6 ≤ n) (p : RowModel m n) : J m ∧ J n := by
  obtain ⟨F,G,H,x,y,z,r⟩ := p
  have q := oneTransfer (firstFive (by omega) x) (firstFive (by omega) y) z r
  rcases q with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨substEnd x a,turnWin (substEnd y b)⟩
  exact ⟨turnWin (substEnd x a),substEnd y b⟩

def paired : Family := [[0,3],[1,4],[2,5]]
def replies6 : List (List Nat) :=
  [[1,9,0,3,0,0,0,0,0],
   [1,18,0,0,260,0,0,257,0],
   [2,9,18,0,3,260,0,0,257,0],
   [1,36,0,0,0,773,0,0,770],
   [2,9,36,0,3,0,773,0,0,770],
   [2,18,36,0,0,260,773,0,257,770],
   [3,9,18,36,0,3,260,773,0,257,770]]

theorem middlePair : Wins paired :=
  StripBook.sound (by decide +kernel : valid paired [] replies6 = true) (by simp [All])

def covered (F G H : Family) (g : List Nat) : Bool :=
  let l := lpart g
  let r := rpart g
  let x := col g
  easier [l] F || easier [r] G ||
    (easier [0::l] F && easier [[x,4]] H) ||
    (easier [0::r] G && easier [[x,5]] H) ||
    (easier [0::l] F && easier [0::r] G && easier [[x,4,5]] H)

theorem fits : CoversRow shortGoals other paired := by
  refine ⟨by unfold lower; decide,?_⟩
  intro g hg
  have ok : lines.all (covered shortGoals other paired) = true := by decide +kernel
  have t := List.all_eq_true.mp ok g hg
  simpa only [touches,lower,covered,Bool.or_eq_true,Bool.and_eq_true,or_assoc,and_assoc] using t

theorem toRowModel {m n : Nat} (x : J m) (y : J n) : RowModel m n := by
  have h : Wins (whole n ++ other) := by
    apply turnWin
    have eq : turn other = shortGoals := by decide +kernel
    rw [eq]
    exact y
  exact ⟨shortGoals,other,paired,x,h,middlePair,fits⟩

theorem exactModel {m n : Nat} (hm : 6 ≤ m) (hn : 6 ≤ n) :
    RowModel m n ↔ J m ∧ J n :=
  ⟨fromRowModel hm hn,fun q => toRowModel q.1 q.2⟩

theorem specialCase : RowModel 14 14 ↔ J 14 := by
  rw [exactModel (by decide) (by decide),and_self]

#print axioms toRowModel
#print axioms exactModel
#print axioms specialCase
end StripBook.Higher.Jagged

