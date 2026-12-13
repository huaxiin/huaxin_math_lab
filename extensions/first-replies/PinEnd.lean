import SevenRace
import ArrowEnds
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x y z : Square} {g : List Square}

theorem front (x : Square) (v : q x=black) (u : candidate S q g) (d : Dir) :
    ∃ z, q z=black ∧ ∀ y, q y=black → posn d y ≤ posn d z := by
  let L := g.filter (fun i => q i==black)
  have test (i) (w : q i=black) : i∈L := List.mem_filter.mpr ⟨u.2.1 _ w,by simp [w]⟩
  have ne : L≠[] := fun h => (List.ne_nil_of_mem (test _ v)) h
  obtain ⟨z,k,t⟩ := smallest (fun i => -posn d i) L ne
  refine ⟨z,eq_of_beq (List.mem_filter.mp k).2,?_⟩
  intro y b
  have := t _ (test _ b)
  omega

theorem retainPair (k : pair q) (u : Turn q x r) : pair r := by
  obtain ⟨a,b,c,e,f⟩ := k
  exact ⟨a,b,keeps u _ c,keeps u _ e,f⟩

theorem backPass (u : Turn q x r) (v : candidate S r g) :
    candidate S (Rules.afterReply q x none) g := by
  refine ⟨v.1,?_,?_⟩
  · intro i k
    by_cases e : i=x
    · subst i;exact v.2.1 _ u.attack
    simp [Rules.afterReply,e] at k
    exact v.2.1 _ (keeps u _ k)
  intro i m w
  by_cases e : i=x
  · simp [Rules.afterReply,e] at w
  simp [Rules.afterReply,e] at w
  exact v.2.2 _ m (whiteKept u w)

theorem pin (S : Square → Prop) (k : pair q) (f : q x=free) :
    ∃ r, Turn q x r ∧ here S q r ∧ lone S r := by
  let q' := Rules.afterReply q x none
  obtain ⟨t,h⟩ := pass S f
  by_cases w : ∃ g, candidate S q' g
  · obtain ⟨g,v⟩ := w
    obtain ⟨d,c,a,e⟩ := form v.1.1
    obtain ⟨z,b,m⟩ := front x t.attack v d
    let y := atPos d c (posn d z+1)
    have f' : q' y≠black := by
      intro i
      have := m y i
      rw [show posn d y=posn d z+1 from (reference _ _ _).2] at this
      omega
    have n : y≠x := fun s => f' (s.symm ▸ t.attack)
    obtain ⟨r,u,l,white⟩ := block S f n (fun i => f' (keeps t _ i))
    have rz : r z=black := by
      by_cases z' : z=x
      · subst z;exact u.attack
      exact keeps u _ (was t b z')
    refine ⟨r,u,l,?_⟩
    by_cases r' : ∃ h, candidate S r h
    · obtain ⟨h',j⟩ := r'
      obtain ⟨a',e'⟩ := collinear (retainPair k t) v e (backPass u j)
      exact endAt (retainPair k u) j e' rz white
    exact fun h j => (r' ⟨h,j⟩).elim
  exact ⟨q',t,h,fun g j => (w ⟨g,j⟩).elim⟩

theorem avoid (w : small q 4) (k : pair q) : ¬Race S p pure 3 0 q := by
  intro R
  cases R with
  | won v => exact noLoss _ w (by decide) v
  | go x _ f j =>
    obtain ⟨r,u,h,v⟩ := pin S k f
    exact finish (add w u) v (j _ u h (fun i => by omega))

#print axioms avoid
end Threats.Speed

