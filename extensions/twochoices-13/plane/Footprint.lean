import Sixteen
noncomputable section
open Classical
namespace Flex.Grid
open Board
namespace Window
/-- These parametrizations may overcount near a boundary. Only inclusion
    in a list of length 7 (respectively 28) is used. -/
def point (u : Window) (i : Nat) : Pt :=
  let j := u.lo+i
  match u.dir with
  | .east => (j,u.fixed.toNat)
  | .north => (u.fixed.toNat,j)
  | .rise => ((u.fixed+j).toNat,j)
  | .fall => ((u.fixed-j).toNat,j)
def seats (u : Window) := (List.range 7).map u.point
@[simp] theorem seatsLen (u : Window) : u.seats.length=7 := by simp [seats]
theorem seat {u : Window} {p : Pt} (s : u.covers 6 p) : p∈u.seats := by
  apply List.mem_map.mpr
  refine ⟨axis u.dir p-u.lo, List.mem_range.mpr (by unfold covers at s;omega),?_⟩
  obtain ⟨d,t,a⟩ := u
  cases p; cases d <;> simp [point,axis,covers,tag] at * <;> omega

def through (p : Pt) (d : Dir) : List Window :=
  (List.range 7).map (fun j => ⟨d,tag d p,axis d p-j⟩)
def star (p : Pt) := through p .east ++ through p .north ++ through p .rise ++ through p .fall
@[simp] theorem starLen (p : Pt) : (star p).length=28 := by simp [star,through]
theorem incidence {u : Window} {p : Pt} (s : u.covers 6 p) : u∈star p := by
  have h : u∈through p u.dir := by
    apply List.mem_map.mpr
    unfold covers at s
    refine ⟨axis u.dir p-u.lo,List.mem_range.mpr (by omega),?_⟩
    cases u; simp only [Window.mk.injEq] at *; exact ⟨True.intro,s.1,by omega⟩
  unfold star
  cases u with | mk d t a =>
    cases d <;> simp only at h <;> simp only [List.mem_append] <;> grind only
end Window

namespace Patch
variable (P : Patch 6) {B W : SetOf Pt}
def openAt (k : Nat) (W : SetOf Pt) := ∀ x, P.line k x → ¬W x
def free (B W : SetOf Pt) (x : Pt) := x∈P.V ∧ ¬B x ∧ ¬W x
def rest (B W : SetOf Pt) : Patch 6 where
  V := P.V.filter (fun x => decide (¬B x ∧ ¬W x))
  E := P.E.filter (fun k => decide (P.openAt k W))
  nv := P.nv.filter _
  ne := P.ne.filter _
  w := P.w
  different := fun _ a _ b => P.different _ (List.mem_filter.mp a).1 _
    (List.mem_filter.mp b).1

variable {P}
@[simp] theorem restV {x : Pt} : x∈(P.rest B W).V ↔ P.free B W x := by
  simp [rest,free]
@[simp] theorem restE {k : Nat} : k∈(P.rest B W).E ↔ k∈P.E ∧ P.openAt k W := by
  simp [rest]
theorem restLine {x : Pt} {k : Nat} :
    (P.rest B W).line k x ↔ P.line k x ∧ ¬B x ∧ ¬W x := by
  simp only [line,restV,free];change
    (_ ∧ (P.w k).covers 6 x) ↔ _
  grind only
theorem fresh (P : Patch 6) : P.rest blank blank = P := by
  have h (k : Nat) : P.openAt k blank := fun _ _ x => x
  have eq {α : Type} (s : List α) : s.filter (fun _ => true) = s := List.filter_eq_self.mpr (fun _ _ => rfl)
  simp [rest,h,blank,eq]
theorem countHit (P : Patch 6) (x : Pt) :
    (P.E.filter (fun k => decide ((P.w k).covers 6 x))).length ≤ 28 := by
  let F := P.E.filter (fun k => decide ((P.w k).covers 6 x))
  have inj {s : List Nat} (n : s.Nodup) (t : s⊆P.E) : (s.map P.w).Nodup := by
    induction s with
    | nil => simp
    | cons a s ih =>
      obtain ⟨b,d⟩ := List.nodup_cons.mp n
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih d (fun {_} u => t (List.mem_cons_of_mem _ u))⟩
      intro e
      obtain ⟨y,v,q⟩ := List.mem_map.mp e
      exact b (P.different y (t (List.mem_cons_of_mem _ v)) a (t List.mem_cons_self) q ▸ v)
  have nd := inj (s:=F) (P.ne.filter _) (fun {_} h => (List.mem_filter.mp h).1)
  have cover : F.map P.w ⊆ Window.star x := by
    intro u v
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp v
    exact Window.incidence (of_decide_eq_true (List.mem_filter.mp g).2)
  have m := nd.length_le_of_subset cover
  rw [List.length_map,Window.starLen] at m
  exact m
#print axioms countHit
end Patch
end Flex.Grid
