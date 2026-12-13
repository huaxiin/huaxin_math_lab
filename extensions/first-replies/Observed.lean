import CountSix
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}

variable {W : Player X S} {s : X}

/-- Two steps of clearance in all four directions. No assumption on
    any position outside those short intervals. -/
def clear (W : Player X S) (s : X) (x : Square) :=
  ∀ d : Dir, ∀ i : Int, -2≤i → i≤2 →
    S (walk x d i) ∧ W.board s (walk x d i)=free

def padded (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  ¬clear W s x ∨ answers W s d x

theorem twoEvery (W : Player X S) (s : X) (d : Dir) : twice (padded W s d) d := by
  intro o
  apply Classical.byContradiction
  intro no
  have one (i : Int) (l : 0≤i) (u : i≤4) :
      ∃ k : Int, i≤k ∧ k≤i+1 ∧ clear W s (walk o d k) := by
    by_cases b : clear W s (walk o d i)
    · exact ⟨i,by omega,by omega,b⟩
    by_cases a : clear W s (walk o d (i+1))
    · exact ⟨i+1,by omega,by omega,a⟩
    exact (no ⟨i,i+1,l,by omega,by omega,by omega,by omega,.inl b,.inl a⟩).elim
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
  obtain ⟨i,j,a,b,c,w,k,m,n⟩ := twoHits h e
  exact no ⟨i,j,a,b,c,w,k,.inr m,.inr n⟩

def manyWays (R : Dir → Square → Prop) (x : Square) :=
  ∃ d e, d≠e ∧ R d x ∧ R e x

theorem capacity (R : Dir → Square → Prop) (x : Square) :
    flag (R .hori x)+flag (R .vert x)+flag (R .up x)+flag (R .down x)
    ≤1+3*flag (manyWays R x) := by
  have a := markLim (R .hori x)
  have b := markLim (R .vert x)
  have c := markLim (R .up x)
  have w := markLim (R .down x)
  by_cases t : manyWays R x
  · rw [markOn t];omega
  rw [markOff t]
  have h (d e : Dir) (ne : d≠e) : flag (R d x)+flag (R e x) ≤ 1 := by
    have := markLim (R d x)
    have := markLim (R e x)
    by_cases k : R d x
    · rw [markOff (fun m : R e x => t ⟨d,e,ne,k,m⟩)];omega
    rw [markOff k];omega
  have := h .hori .vert (by intro v;cases v)
  have := h .hori .up (by intro v;cases v)
  have := h .hori .down (by intro v;cases v)
  have := h .vert .up (by intro v;cases v)
  have := h .vert .down (by intro v;cases v)
  have := h .up .down (by intro v;cases v)
  omega

set_option maxHeartbeats 1200000 in
theorem ninth (R : Dir → Square → Prop) (v : ∀ d, twice (R d) d) (a b : Int) (m n : Nat) :
    (m:Int)*n ≤ 9*area a b m n (fun x => flag (manyWays R x))+12*((m:Int)+n) := by
  let V := fun d => value (R d) d
  have u (x : Square) : 1≤9*flag (manyWays R x) + delta .hori (V .hori) x +
      delta .vert (V .vert) x + delta .up (V .up) x + delta .down (V .down) x := by
    have := capacity R x
    have := (per (v .hori) x).2
    have := (per (v .vert) x).2
    have := (per (v .up) x).2
    have := (per (v .down) x).2
    unfold V
    omega
  have w := boxMono a b m n (f:=fun _ => 1) u
  rw [boxConst] at w
  simp only [boxAdd,boxScale] at w
  have lim (d : Dir) (x) : -4≤V d x ∧ V d x≤0 := (per (v d) x).1
  have := Density.horizontal a b m n _ (lim .hori)
  have := Density.vertical a b m n _ (lim .vert)
  have := rising a b m n _ (lim .up)
  have := falling a b m n _ (lim .down)
  omega

theorem plane (W : Player X (fun _ => True)) (s : X) (e : W.board s=(fun _ => free))
    (a b : Int) (m n : Nat) :
    (m:Int)*n ≤ 9*area a b m n (fun x => flag (bends W s x))+12*((m:Int)+n) := by
  apply ninth (answers W s)
  intro d x
  exact twoHits (fun _ _ _ => trivial) (by intro i _ _;rw [e])

#print axioms twoEvery
#print axioms plane
end Threats.Test

