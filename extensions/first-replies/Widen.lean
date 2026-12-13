import FirstCapacity
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {i j : Int}
variable {W : Player X S} {s r : X} {n : Nat}

noncomputable def full (W : Player X S) (s : X) (d : Dir) (x : Square) : Int := by
  classical
  exact if clear W s x then tax W s d x else 3

theorem padLim (W : Player X S) (s : X) (d : Dir) (x : Square) :
    0≤full W s d x ∧ full W s d x≤3 := by
  unfold full;split
  · exact limits _ _ _ _
  decide

theorem enough (W : Player X S) (s : X) (d : Dir) (o : Square) :
    6≤six (fun t => full W s d (walk o d t)) := by
  apply Classical.byContradiction
  intro no
  let f := fun t => full W s d (walk o d t)
  have one (i : Int) (l : 0≤i) (u : i≤4) :
      ∃ k : Int, i≤k ∧ k≤i+1 ∧ clear W s (walk o d k) := by
    by_cases b : clear W s (walk o d i)
    · exact ⟨i,by omega,by omega,b⟩
    by_cases a : clear W s (walk o d (i+1))
    · exact ⟨i+1,by omega,by omega,a⟩
    have v : 3≤f i := by simp [f,full,b]
    have w : 3≤f (i+1) := by simp [f,full,a]
    exact (no (twoMarks f (fun _ _ _ => (padLim _ _ _ _).1)
      l (by omega) (by omega) (by omega) (by omega) v w)).elim
  have good (j : Int) (l : -1≤j) (u : j≤6) :
      S (walk o d j) ∧ W.board s (walk o d j)=free := by
    let i := if j<2 then (0:Int) else if j<4 then 2 else 4
    have z : 0≤i ∧ i≤4 ∧ j-2≤i ∧ i+1≤j+2 := by
      unfold i;split <;> repeat' split
      all_goals omega
    obtain ⟨k,g,a,c⟩ := one i z.1 z.2.1
    have t := c d (j-k) (by omega) (by omega)
    rw [addWalk,show k+(j-k)=j by omega] at t
    exact t
  have h : frame S o d := fun j l u => (good j l u).1
  have e : empty8 (W.board s) o d := fun j l u => (good j l u).2
  have m (k : Int) : tax W s d (walk o d k)≤full W s d (walk o d k) := by
    unfold full;split
    · omega
    exact (limits _ _ _ _).2
  have := total h e
  have := m 0
  have := m 1
  have := m 2
  have := m 3
  have := m 4
  have := m 5
  simp only [six] at *
  omega

def potential (a b c d e : Int) : Int :=
  min 0 (min (a-1) (min ((a+b)-2)
    (min ((a+b+c)-3) (min ((a+b+c+d)-4) ((a+b+c+d+e)-5)))))

theorem unitFee {a b c d e f : Int} (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (u : 0≤d) (v : 0≤e) (w : f≤3) (k : 6≤a+b+c+d+e+f) :
    (-4≤potential a b c d e ∧ potential a b c d e≤0) ∧
    1≤a+potential b c d e f-potential a b c d e := by
  unfold potential
  omega


noncomputable def V (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  potential (full W s d x) (full W s d (walk x d 1)) (full W s d (walk x d 2))
    (full W s d (walk x d 3)) (full W s d (walk x d 4))

theorem step (W : Player X S) (s : X) (d : Dir) (x : Square) :
    (-4≤V W s d x ∧ V W s d x≤0) ∧
    1≤full W s d x+delta d (V W s d) x := by
  have r := enough W s d x
  simp only [six,stay] at r
  have k := unitFee (padLim _ _ _ _).1 (padLim _ _ _ _).1 (padLim _ _ _ _).1
    (padLim _ _ _ _).1 (padLim _ _ _ _).1 (padLim _ _ _ _).2 r
  unfold delta V
  simp only [addWalk]
  rw [←Int.add_sub_assoc]
  exact k

#print axioms enough
#print axioms step
end Threats.Test

