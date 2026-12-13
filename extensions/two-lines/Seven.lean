import Criterion
import StripGeometry
open Relay Relay.Mark
namespace Threats
abbrev Square := Int × Int

def pixels (f : Int → Square) := (List.range 7).map (fun (i : Nat) => f (i : Int))
def lines (g : List Square) :=
  (∃ x y d : Int, StripGeometry.slope d ∧ g = pixels (fun i => (x+i,y+d*i))) ∨
  (∃ x y : Int, g = pixels (fun i => (x,y+i)))

def whole (p : Board Square) : StripGeometry.Board := fun x y => p (x,y) = black
def PlaneDefense : Prop :=
  ∃ I : Board Square → Prop, I (fun _ => free) ∧
    (∀ p, I p → StripGeometry.StripSafe (whole p)) ∧
    (∀ p, I p → ∀ x, p x = free → ∃ q, I q ∧ Full p x q)

theorem points {f : Int → Square} {p : Board Square} :
    (∀ j ∈ pixels f, p j = black) ↔ ∀ i, StripGeometry.inside 7 i → p (f i) = black := by
  constructor
  · intro h i r
    unfold StripGeometry.inside at r
    exact h _ (List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by
      rw [Int.toNat_of_nonneg r.1]⟩)
  intro h j hj
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  have t := List.mem_range.mp hz
  exact h _ (by unfold StripGeometry.inside; omega)

theorem boardCheck (p : Board Square) :
    ¬loss lines p ↔ StripGeometry.StripSafe (whole p) := by
  constructor
  · intro h
    constructor
    · intro x y d k g
      exact h ⟨_,.inl ⟨x,y,d,k,rfl⟩,points.mpr g⟩
    intro x y g
    exact h ⟨_,.inr ⟨x,y,rfl⟩,points.mpr g⟩
  rintro h ⟨g,G,t⟩
  rcases G with ⟨x,y,d,k,rfl⟩|⟨x,y,rfl⟩
  · exact h.across x y d k (points.mp t)
  exact h.vertical x y (points.mp t)

theorem passes : PlaneDefense ↔ Defends (loss lines) := by
  constructor
  · rintro ⟨I,e,u,v⟩
    refine ⟨I,e,fun p k => (boardCheck p).mpr (u p k),?_⟩
    intro p k x r
    obtain ⟨q,t,z⟩ := v p k x r
    exact ⟨q,t,z.1⟩
  intro h
  have mono : BlackMono (loss lines) := by
    rintro p q t ⟨g,k,u⟩
    exact ⟨g,k,fun i hi => t i (u i hi)⟩
  obtain ⟨I,e,u,v⟩ := noPass mono h
  exact ⟨I,e,fun p k => (boardCheck p).mp (u p k),v⟩

theorem planeIff : PlaneDefense ↔ ∀ t, generated lines t → occupied t :=
  passes.trans exactCriterion
theorem directCertificate :
    PlaneDefense ↔ ∃ D, (∀ g, lines g → D (goal g)) ∧
      (∀ t, D t → occupied t) ∧ ClosedUnder D :=
  passes.trans certificateIff

#print axioms planeIff
#print axioms directCertificate
end Threats

