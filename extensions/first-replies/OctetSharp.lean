import OctetRows
open Relay Relay.Mark
namespace Threats.Octet
open Rules Correlation Band Intervals

/-- In a 225 by 8 board, 120 horizontal intervals of length 15 require
    four sites each. There are 225 vertical and 218 + 218 diagonal
    windows requiring two sites each. This totals 1802 > 1800. -/
def tag (i : Nat) : Dir :=
  if i<480 then .hori else if i<930 then .vert else if i<1366 then .up else .down

def origin (i : Nat) : Square :=
  if i<480 then (15*(i/32:Nat),((i/4)%8:Nat)) else
  if i<930 then ((i/2:Nat)-240,0) else
  if i<1366 then ((i/2:Nat)-465,0) else ((i/2:Nat)-683,7)

def rank (i : Nat) := if i<480 then i%4 else i%2

theorem rangeRank (i : Nat) : rank i < need (tag i) := by
  unfold rank tag
  split <;> repeat' split
  all_goals simp only [need]; omega

def rectangle : List Square :=
  (List.range 1800).map fun j => ((j/8:Nat),(j%8:Nat))

theorem bounds (i : Nat) (h : i < 1802) (x : Square) (m : x ∈ beam (origin i) (tag i)) :
    0 ≤ x.1 ∧ x.1 < 225 ∧ 0 ≤ x.2 ∧ x.2 < 8 := by
  obtain ⟨k,l,r,rfl⟩ := member m
  unfold tag at r ⊢
  unfold origin
  split <;> repeat' split
  all_goals simp_all only [width,walk,ite_true,ite_false] <;> omega

theorem placedAt (i : Nat) (h : i < 1802) (x : Square) (m : x ∈ beam (origin i) (tag i)) :
    x ∈ rectangle := by
  have t := bounds i h x m
  refine List.mem_map.mpr ⟨(x.1*8+x.2).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Prod.ext <;> dsimp <;> omega

theorem sameBeam (i j : Nat) (x : Square) (a : x ∈ beam (origin i) (tag i))
    (b : x ∈ beam (origin j) (tag j)) (same : tag i = tag j) : origin i = origin j := by
  obtain ⟨k,s,v,rfl⟩ := member a
  obtain ⟨l,t,w,e⟩ := member b
  unfold tag at same
  split at same <;> repeat' split at same
  all_goals first | contradiction | skip
  all_goals simp_all only [origin,tag,ite_false,ite_true,walk,width,Prod.mk.injEq] <;> try omega
  all_goals exact ⟨by omega, trivial⟩

theorem identify (i j : Nat) (h : tag i = tag j) (e : origin i = origin j)
    (r : rank i = rank j) : i=j := by
  unfold tag at h
  split at h <;> repeat' split at h
  all_goals first | contradiction | skip
  all_goals simp_all only [origin,rank,ite_false,ite_true,Prod.mk.injEq] <;> omega

theorem different (a b : Square) (d e : Dir)
    (h : axis a d = axis b e) : d=e := by
  apply Classical.byContradiction
  intro n
  let p := walk a d 1
  have inside : axis a d p := by cases d <;> simp only [axis,p,coord,walk] <;> omega
  have first : axis b e a := h ▸ (show axis a d a from rfl)
  have last : axis b e p := h ▸ inside
  have r := pointByTwo d e n (x:=p) (y:=a) inside (Eq.trans last (Eq.symm first))
  have r1 := congrArg Prod.fst r
  have r2 := congrArg Prod.snd r
  cases d <;> simp only [p,walk] at r1 r2 <;> omega

theorem crowd {I : Board Square → Prop} (c : Closed (loss strip8) I)
    (s : independent I axes) : False := by
  let f (i : Nat) := kept I (origin i) (tag i)
  let site (i : Nat) : Square := ((f i)[rank i]?).getD (0,0)
  have good (i) (h : i < 1802) : rank i < (f i).length :=
    Nat.lt_of_lt_of_le (rangeRank i) (access c _ _ (fun x m => (bounds i h x m).2.2))
  have point (i) (h : i < 1802) : (f i)[rank i]? = some (site i) := by
    simp [site,List.getElem?_eq_getElem (good i h)]
  have information (i) (hi : i ∈ List.range 1802) := keptMem.mp
    (show site i ∈ kept I (origin i) (tag i) from
      List.mem_of_getElem? (point i (List.mem_range.mp hi)))
  have un (i) (hi : i ∈ List.range 1802) (j) (hj : j ∈ List.range 1802)
      (eq : site i=site j) : i=j := by
    obtain ⟨u,k⟩ := information i hi
    obtain ⟨v,l⟩ := information j hj
    rw [← eq] at v l
    have a : axis (origin i) (tag i) = axis (origin j) (tag j) :=
      Classical.byContradiction fun n => s
        (asAxis _ _) (asAxis _ _) n _ k l
    have d := different _ _ _ _ a
    have e := sameBeam _ _ _ u v d
    have nd : (f i).Nodup := (simple _ _).sublist List.filter_sublist
    have same : f i=f j := by simp only [f,e,d]
    apply identify _ _ d e
    apply nd.eq_of_getElem?_eq (good i (List.mem_range.mp hi))
    rw [point _ (List.mem_range.mp hi),same,point _ (List.mem_range.mp hj),eq]
  have counted := quotaMap site _ List.nodup_range un
  have inc : (List.range 1802).map site ⊆ rectangle := by
    intro x u
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp u
    exact placedAt _ (List.mem_range.mp h) _ (information i h).1
  have amount := counted.length_le_of_subset inc
  simp only [rectangle,List.length_map,List.length_range] at amount
  omega

theorem stripLower {I : Board Square → Prop} (c : Closed (loss strip8) I)
    (s : separates I axes) : False :=
  crowd c (ownersDisjoint c linearAxes s)

theorem sharpPlaneEight :
    (∃ I, real windows I ∧ separates I twoAxes) ∧
    ¬ (∃ I, Closed (loss windows) I ∧ separates I axes) := by
  refine ⟨planeEight,?_⟩
  rintro ⟨I,c,s⟩
  apply stripLower (I:=I) _ s
  exact ⟨c.empty,fun p hp ⟨g,k,w⟩ => c.safe p hp ⟨g,k.1,w⟩,c.play⟩

#print axioms stripLower
#print axioms sharpPlaneEight
end Threats.Octet

