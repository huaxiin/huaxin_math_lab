import Straight
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}

variable {R : Square → Prop} {a b : Int}

def twice (R : Square → Prop) (d : Dir) :=
  ∀ x, ∃ i j : Int, 0≤i ∧ i≤5 ∧ 0≤j ∧ j≤5 ∧ i≠j ∧
    R (walk x d i) ∧ R (walk x d j)

theorem summed (h : twice R d) (x : Square) :
    2≤flag (R x)+flag (R (walk x d 1))+flag (R (walk x d 2))+
      flag (R (walk x d 3))+flag (R (walk x d 4))+flag (R (walk x d 5)) := by
  obtain ⟨i,j,l,m,n,u,t,e,g⟩ := h x
  have a (r : Int) (w : 0≤r) (q : r≤5) (z : R (walk x d r)) :
      (r=0 ∧ flag (R x)=1) ∨ (r=1 ∧ flag (R (walk x d 1))=1) ∨
      (r=2 ∧ flag (R (walk x d 2))=1) ∨ (r=3 ∧ flag (R (walk x d 3))=1) ∨
      (r=4 ∧ flag (R (walk x d 4))=1) ∨ (r=5 ∧ flag (R (walk x d 5))=1) := by
    have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,markOn (by simpa using z)⟩
    · exact .inr (.inl ⟨rfl,markOn z⟩)
    · exact .inr (.inr (.inl ⟨rfl,markOn z⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl,markOn z⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,markOn z⟩))))
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl,markOn z⟩))))
  have := a _ l m e
  have := a _ n u g
  have := markLim (R x)
  have := markLim (R (walk x d 1))
  have := markLim (R (walk x d 2))
  have := markLim (R (walk x d 3))
  have := markLim (R (walk x d 4))
  have := markLim (R (walk x d 5))
  omega

def penalty (a b c d e : Int) : Int :=
  min 0 (min (3*a-1) (min (3*(a+b)-2)
    (min (3*(a+b+c)-3) (min (3*(a+b+c+d)-4) (3*(a+b+c+d+e)-5)))))

theorem fee {a b c d e f : Int} (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (u : 0≤d) (v : 0≤e) (w : f≤1) (k : 2≤a+b+c+d+e+f) :
    (-4≤penalty a b c d e ∧ penalty a b c d e≤0) ∧
    1≤3*a+penalty b c d e f-penalty a b c d e := by
  unfold penalty
  omega

noncomputable def value (R : Square → Prop) (d : Dir) (x : Square) :=
  penalty (flag (R x)) (flag (R (walk x d 1))) (flag (R (walk x d 2)))
    (flag (R (walk x d 3))) (flag (R (walk x d 4)))

theorem per (h : twice R d) (x : Square) :
    (-4≤value R d x ∧ value R d x≤0) ∧
    1≤3*flag (R x)+delta d (value R d) x := by
  have k := fee (markLim _).1 (markLim _).1 (markLim _).1
    (markLim _).1 (markLim _).1 (markLim _).2 (summed h x)
  unfold delta value
  simp only [addWalk]
  rw [←Int.add_sub_assoc]
  exact k

#print axioms per
end Threats.Test

