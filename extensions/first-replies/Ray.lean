import Commitments
import Forced
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Force Octet

structure Ray where
  base : Square
  d : Dir
  rev : Bool

def pos (s : Ray) (i : Int) :=
  walk s.base s.d (if s.rev then -i else i)

theorem zero (s : Ray) : pos s 0=s.base := by
  unfold pos
  cases s.d <;> simp [walk]

theorem same (s : Ray) (i : Int) : coord s.d (pos s i)=coord s.d s.base := by
  unfold pos
  cases s.d <;> simp only [coord,walk] <;> omega

theorem different (s : Ray) (i j : Int) (e : pos s i=pos s j) : i=j := by
  unfold pos at e
  cases h : s.d <;> cases w : s.rev <;> simp [h,w,walk] at e <;> omega

theorem near (s : Ray) (i : Int) (z : Square) (h : unit (pos s i) z)
    (a : coord s.d z=coord s.d s.base) : z=pos s (i+1) ∨ z=pos s (i-1) := by
  obtain ⟨n,r⟩ := h
  unfold pos at *
  cases c : s.d <;> cases w : s.rev <;>
    simp only [c,w,walk,coord,Prod.ext_iff,ite_true,Bool.false_eq_true,ite_false,ne_eq] at n r a ⊢ <;>
    omega

theorem seven (o : Square) (d : Dir) (a : Int) :
    lines (pixels fun i => walk o d (a+i)) := by
  cases d with
  | hori =>
    refine .inl ⟨o.1+a,o.2,0,.inr (.inl rfl),?_⟩
    congr 1; funext i; simp [walk,Int.add_assoc]
  | vert =>
    refine .inr ⟨o.1,o.2+a,?_⟩
    congr 1; funext i; simp [walk,Int.add_assoc]
  | up =>
    refine .inl ⟨o.1+a,o.2+a,1,.inr (.inr rfl),?_⟩
    congr 1; funext i; simp [walk,Int.add_assoc]
  | down =>
    refine .inl ⟨o.1+a,o.2-a,-1,.inl rfl,?_⟩
    congr 1; funext i; apply Prod.ext <;> simp [walk] <;> omega

theorem segment (s : Ray) (a : Int) :
    ∃ g, lines g ∧ ∀ y ∈ g, ∃ k, a≤k ∧ k≤a+6 ∧ y=pos s k := by
  cases w : s.rev
  · refine ⟨_,seven s.base s.d a,?_⟩
    intro y m
    obtain ⟨i,l,r,e⟩ := indexOfPixel m
    exact ⟨a+i,by omega,by omega,by simpa [pos,w] using e⟩
  refine ⟨_,seven s.base s.d (-a-6),?_⟩
  intro y m
  obtain ⟨i,l,r,e⟩ := indexOfPixel m
  refine ⟨a+6-i,by omega,by omega,?_⟩
  rw [e]
  simp only [pos,w,ite_true]
  congr 1
  omega

variable {I : Board Square → Prop} {q r : Board Square}
variable {p : Table} {M : Square → Prop} {s : Ray}

/-- Available for the given line. Marked transverse attacks can be
    filled with no white on the line. -/
def slot (p : Table) (M : Square → Prop) (s : Ray) (i : Int) :=
  ¬ (M (pos s i) ∧ cross p s.d (pos s i))

theorem must (c : Closed (loss lines) I) (w : I q)
    (s : Ray) (a i : Int)
    (f : ∀ j, a≤j → j≤a+6 → j≠i → q (pos s j)=black) :
    q (pos s i)=white := by
  obtain ⟨g,m,e⟩ := segment s a
  apply mustWhite c w m
  intro y u t
  obtain ⟨j,h,b,rfl⟩ := e y u
  exact f j h b (fun v => t (congrArg _ v))

theorem openSix (c : Closed (loss lines) I) (v : I q) (s : Ray)
    (a : Int) (_lo : 0≤a) (_hi : a≤5)
    (full : ∀ i, 0≤i → i≤5 → i≠a → q (pos s i)=black)
    (x : q (pos s a)=free) (u : q (pos s (-1))=free) (t : q (pos s 6)=free) :
    False := by
  obtain ⟨r,w,h⟩ := c.play _ v _ x
  have all (i : Int) (l : 0≤i) (e : i≤5) : r (pos s i)=black := by
    by_cases d : i=a
    · subst i; exact h.attack
    exact keeps h _ (full i l e d)
  have j := must c w s (-1) (-1) (fun i l e n => all i (by omega) (by omega))
  have k := must c w s 0 6 (fun i l e n => all i (by omega) (by omega))
  have v := different s _ _ (h.unique _ _ ⟨u,j⟩ ⟨t,k⟩)
  omega

#print axioms openSix
end Threats.Density

