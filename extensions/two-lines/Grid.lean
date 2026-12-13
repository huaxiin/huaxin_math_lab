import Counting
import Seven
open Relay
namespace Threats.Correlation

/-- In every translated 7 by 28 rectangle: 28 horizontal windows, 28
    vertical windows, 22 of each diagonal slope. -/
def deck (a b : Int) (k : Nat) : List Square :=
  if k < 28 then pixels (fun i => (a+7*(k/7:Nat)+i,b+(k%7:Nat)))
  else if k < 56 then pixels (fun i => (a+(k:Int)-28,b+i))
  else if k < 78 then pixels (fun i => (a+(k:Int)-56+i,b+i))
  else pixels (fun i => (a+(k:Int)-78+i,b+6-i))

def rect (a b : Int) : List Square := (List.range 196).map fun i =>
  (a+(i/7:Nat),b+(i%7:Nat))

theorem deckSeven (a b : Int) (k : Nat) : lines (deck a b k) := by
  unfold deck
  split
  · refine .inl ⟨a+7*(k/7:Nat),b+(k%7:Nat),0,.inr (.inl rfl),?_⟩
    simp
  split
  · exact .inr ⟨_,_,rfl⟩
  split
  · refine .inl ⟨a+(k:Int)-56,b,1,.inr (.inr rfl),?_⟩
    simp
  refine .inl ⟨a+(k:Int)-78,b+6,-1,.inl rfl,?_⟩
  simp [Int.sub_eq_add_neg]

theorem indexOfPixel {p : Square} {f : Int → Square} (h : p ∈ pixels f) :
    ∃ i : Int, 0 ≤ i ∧ i < 7 ∧ p = f i := by
  obtain ⟨z,w,e⟩ := List.mem_map.mp h
  have k := List.mem_range.mp w
  exact ⟨z,by omega,by omega,e.symm⟩

theorem boundDeck (a b : Int) (k : Nat) (hk : k < 100) (p : Square)
    (h : p ∈ deck a b k) :
    a ≤ p.1 ∧ p.1 < a+28 ∧ b ≤ p.2 ∧ p.2 < b+7 := by
  unfold deck at h
  split at h
  · obtain ⟨i,l,r,rfl⟩ := indexOfPixel h
    dsimp; omega
  split at h
  · obtain ⟨i,l,r,rfl⟩ := indexOfPixel h
    dsimp; omega
  split at h <;> obtain ⟨i,l,r,rfl⟩ := indexOfPixel h <;> dsimp <;> omega

theorem inRect (a b : Int) (k : Nat) (hk : k < 100) (p : Square)
    (h : p ∈ deck a b k) : p ∈ rect a b := by
  obtain ⟨u,v,w,r⟩ := boundDeck a b k hk p h
  refine List.mem_map.mpr ⟨((p.1-a)*7+(p.2-b)).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Prod.ext <;> dsimp <;> omega

/-- Different windows going in the same direction are disjoint. -/
inductive Dir | hori | vert | up | down
def coord (d : Dir) (p : Square) : Int :=
  match d with
  | .hori => p.2
  | .vert => p.1
  | .up => p.1 - p.2
  | .down => p.1 + p.2

def direction (k : Nat) : Dir :=
  if k < 28 then .hori else if k < 56 then .vert else if k < 78 then .up else .down

theorem same (a b : Int) (k : Nat) (p q : Square)
    (u : p ∈ deck a b k) (v : q ∈ deck a b k) :
    coord (direction k) p = coord (direction k) q := by
  unfold direction
  split
  · rename_i r
    simp only [deck,r,ite_true] at u v
    obtain ⟨_,_,_,rfl⟩ := indexOfPixel u
    obtain ⟨_,_,_,rfl⟩ := indexOfPixel v
    rfl
  rename_i r
  split
  · rename_i s
    simp only [deck,r,s,ite_false,ite_true] at u v
    obtain ⟨_,_,_,rfl⟩ := indexOfPixel u
    obtain ⟨_,_,_,rfl⟩ := indexOfPixel v
    rfl
  rename_i s
  split <;> rename_i t <;> simp only [deck,r,s,t,ite_false,ite_true] at u v <;>
    obtain ⟨i,_,_,rfl⟩ := indexOfPixel u <;>
    obtain ⟨j,_,_,rfl⟩ := indexOfPixel v <;> simp only [coord] <;> omega

theorem uniqueIndex (a b : Int) (k l : Nat) (p : Square)
    (u : p ∈ deck a b k) (v : p ∈ deck a b l) (d : direction k = direction l) : k=l := by
  unfold direction at d
  unfold deck at u v
  repeat' first | split at d | contradiction
  all_goals
    simp_all only [ite_true,ite_false]
    obtain ⟨i,t,r,e⟩ := indexOfPixel u
    obtain ⟨j,w,s,g⟩ := indexOfPixel v
    have z := e.symm.trans g
    simp only [Prod.mk.injEq] at z
    omega

theorem pointByTwo (d e : Dir) {x y : Square} (n : d≠e)
    (h : coord d x = coord d y) (r : coord e x = coord e y) : x=y := by
  cases d <;> cases e <;> first | contradiction |
    (simp only [coord] at h r; apply Prod.ext <;> omega)

theorem deckSparse (a b : Int) (k l : Nat) (n : k≠l) : sparsely (deck a b) k l := by
  intro p u v
  refine ⟨u,v,?_⟩
  intro q i j
  exact pointByTwo _ _ (fun e => n (uniqueIndex a b k l p u v e))
    (same a b k q p i u) (same a b l q p j v)

def defendedHere (I : Board Square → Prop) (a b : Int) :=
  ∀ k, k < 100 → filled I (deck a b k)

theorem rectangle {bad : Board Square → Prop} {I : Board Square → Prop}
    (c : Closed bad I) (a b : Int) (g : defendedHere I a b)
    (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k l : Nat, k < 100 ∧ l < 100 ∧ k ∉ skip ∧ l ∉ skip ∧ k≠l ∧
      coupled I (deck a b k) (deck a b l) := by
  obtain ⟨js,n,r,t⟩ := trim (List.range 100) skip List.nodup_range
  have bd (k) (h : k ∈ js) := List.mem_range.mp (r _ h).1
  have big : (rect a b).length < 2*js.length := by
    simp only [List.length_range,rect,List.length_map] at t ⊢
    omega
  obtain ⟨k,u,l,v,w,z⟩ := count c (deck a b) js n (fun i e => g i (bd _ e))
    (fun k _ l _ => deckSparse a b k l) (rect a b)
    (fun k hi => inRect a b k (bd _ hi)) big
  exact ⟨k,l,bd k u,bd l v,(r _ u).2,(r _ v).2,w,z⟩

theorem planeRectangle {I : Board Square → Prop} (c : Closed (loss lines) I)
    (a b : Int) (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k l : Nat, k < 100 ∧ l < 100 ∧ k ∉ skip ∧ l ∉ skip ∧ k≠l ∧
      coupled I (deck a b k) (deck a b l) :=
  rectangle c a b (fun k _ p hp z => c.safe p hp ⟨_,deckSeven a b k,z⟩) skip few

#print axioms rectangle
#print axioms planeRectangle
end Threats.Correlation

