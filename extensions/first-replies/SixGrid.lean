import ArrowSeven
open Relay Relay.Mark
namespace Threats.Short
open Arrow Correlation

def face (k : Nat) : Dir :=
  if k<12 then .hori else if k<24 then .vert else if k<31 then .up else .down

/-- Offset zero is the left (or lower) extra end. The six central
    sites have offsets 1 through 6. Offset 7 is the other extra end. -/
def atPoint (a b : Int) (k : Nat) (t : Int) : Square :=
  if k<12 then (a-1+6*(k/6:Nat)+t,b+1+(k%6:Nat))
  else if k<24 then (a+(k:Int)-12,b+t)
  else if k<31 then (a+(k:Int)-25+t,b+t)
  else (a+(k:Int)-32+t,b+7-t)

def core (a b : Int) (k : Nat) :=
  (List.range 6).map fun (t : Nat) => atPoint a b k (t+1)
def box (a b : Int) := (List.range 72).map fun t =>
  (a+(t/6:Nat),b+1+(t%6:Nat))

theorem specs (a b : Int) (k : Nat) :
    (core a b k).length=6 ∧ (core a b k).Nodup := by
  refine ⟨by simp [core],Octet.quotaMap _ (List.range 6) List.nodup_range ?_⟩
  intro i _ j _ h
  simp only [atPoint] at h
  repeat' split at h
  all_goals simp only [Prod.mk.injEq] at h <;> omega

theorem inside {a b : Int} {k : Nat} {x} (h : x ∈ core a b k) :
    ∃ t : Int, 1≤t ∧ t≤6 ∧ x=atPoint a b k t := by
  obtain ⟨i,g,e⟩ := List.mem_map.mp h
  have := List.mem_range.mp g
  exact ⟨(i:Int)+1,by omega,by omega,e.symm⟩

theorem bounded (a b : Int) (k : Nat) (u : k<38) (x) (h : x ∈ core a b k) :
    x ∈ box a b := by
  have geom : a≤x.1 ∧ x.1<a+12 ∧ b+1≤x.2 ∧ x.2<b+7 := by
    obtain ⟨t,l,m,rfl⟩ := inside h
    unfold atPoint
    repeat' split
    all_goals dsimp; omega
  refine List.mem_map.mpr ⟨((x.1-a)*6+(x.2-b-1)).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Prod.ext <;> dsimp <;> omega

theorem constant (a b : Int) (k : Nat) (i j : Int) :
    coord (face k) (atPoint a b k i) = coord (face k) (atPoint a b k j) := by
  unfold face
  repeat' split
  all_goals simp_all only [atPoint,ite_true,ite_false,coord] <;> omega

theorem parallel (a b : Int) (k : Nat) :
    ∀ x ∈ core a b k, ∀ y ∈ core a b k, coord (face k) x=coord (face k) y := by
  intro x u y v
  obtain ⟨i,_,_,rfl⟩ := inside u
  obtain ⟨j,_,_,rfl⟩ := inside v
  exact constant _ _ _ _ _

theorem index (a b : Int) (k : Nat) (_ : k<38) (l : Nat) (_ : l<38)
    (x) (u : x ∈ core a b k) (v : x ∈ core a b l) (e : face k=face l) : k=l := by
  unfold face at e
  repeat' first | split at e | contradiction
  all_goals
    obtain ⟨i,h,g,r⟩ := inside u
    obtain ⟨j,w,f,s⟩ := inside v
    have t := r.symm.trans s
    simp_all only [atPoint,ite_true,ite_false,Prod.mk.injEq]
    omega

theorem hole (p : Table) (a b : Int) (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k, k<38 ∧ k ∉ skip ∧ ∃ z ∈ core a b k, ∀ x ∈ core a b k, x≠z → cross p (face k) x := by
  apply overload p _ _ 38 (box a b) (bounded a b) _ (index a b) skip
  · simp only [box,List.length_range,List.length_map]; omega
  intro k _ e
  have h := (specs a b k).1
  simp [e] at h

#print axioms hole
end Threats.Short

