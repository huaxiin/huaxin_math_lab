import Seats
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}

open Short

theorem along (a b : Int) (k : Nat) (i : Int) :
    walk (atPoint a b k 1) (face k) i=atPoint a b k (i+1) := by
  unfold face
  repeat' split
  all_goals apply Prod.ext <;> simp_all only [atPoint,walk,ite_true,ite_false] <;> omega

theorem middle (a b : Int) (k : Nat) (i : Int) (l : 0≤i) (u : i≤5) :
    walk (atPoint a b k 1) (face k) i ∈ core a b k := by
  rw [along]
  exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg l]⟩

def recorded (W : Player X S) (s : X) (a b : Int) (k : Nat) (x : Square) :=
  x∈core a b k ∧ seen W s (atPoint a b k 1) (face k) x

variable {W : Player X S} {s : X} {a b : Int}

theorem recordTwo (e : ∀ x, region a b x → S x ∧ W.board s x=free)
    (k : Nat) (u : k<38) :
    ∃ x y, x≠y ∧ recorded W s a b k x ∧ recorded W s a b k y := by
  let o := atPoint a b k 1
  have r (i : Int) (h : -1≤i) (m : i≤6) : region a b (walk o (face k) i) := by
    unfold o;rw [along]
    exact halo _ _ _ _ u (by omega) (by omega)
  have h : frame S o (face k) := fun i l m => (e _ (r i l m)).1
  have f : empty8 (W.board s) o (face k) := fun i l m => (e _ (r i l m)).2
  obtain ⟨i,j,l,m,t,y,w,z,v⟩ := twoOn h f
  exact ⟨_,_,fun q => w (different (lane o (face k)) i j q),
     ⟨middle a b k i l m,z⟩,middle a b k j t y,v⟩

/-- Both histories for each recorded site use only black moves in
    the nominated 14-column, 8-row frame. -/
theorem fourteen (e : ∀ x, region a b x → S x ∧ W.board s x=free) :
    ∃ x y, x∈box a b ∧ y∈box a b ∧ x≠y ∧
      double (recorded W s a b) face 38 x ∧ double (recorded W s a b) face 38 y := by
  apply twoBends
  · simp [box]
  · exact fun k h x f => Short.bounded _ _ k h x f.1
  · exact recordTwo e
  exact fun k h j u x g t => Short.index a b k h j u x g.1 t.1

theorem readBack (e : ∀ x, region a b x → S x ∧ W.board s x=free)
    (m : double (recorded W s a b) face 38 x) : bends W s x := by
  obtain ⟨k,j,t,u,l,r,y⟩ := m
  have w (k : Nat) (u : k<38) (g : recorded W s a b k x) : answers W s (face k) x := by
    have r (i : Int) (h : -1≤i) (m : i≤6) :
        region a b (walk (atPoint a b k 1) (face k) i) := by
      rw [along]
      exact halo _ _ _ _ u (by omega) (by omega)
    exact ⟨atPoint a b k 1,fun i a b => (e _ (r i a b)).1,fun i a b => (e _ (r i a b)).2,g.2⟩
  exact ⟨_,_,l,w _ t r,w _ u y⟩

theorem small (e : ∀ x, region a b x → S x ∧ W.board s x=free) :
    ∃ x y, x∈box a b ∧ y∈box a b ∧ x≠y ∧ bends W s x ∧ bends W s y := by
  obtain ⟨x,y,g,h,l,c,r⟩ := fourteen e
  exact ⟨x,y,g,h,l,readBack e c,readBack e r⟩

#print axioms fourteen
#print axioms small
end Threats.Test

