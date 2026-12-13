import Corners
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}

theorem capacity (p : Table) (M : Square → Prop) (x : Square) :
    flag (retain p M .hori x)+flag (retain p M .vert x)+
    flag (retain p M .up x)+flag (retain p M .down x)+hitBy p M x ≤ 1+3*flag (¬M x) := by
  have g (d) := markLim (retain p M d x)
  have := g .hori
  have := g .vert
  have := g .up
  have := g .down
  by_cases a : M x
  · have n : hitBy p M x=0 := markOff (fun t => t.1 a)
    have q (d) (e : p.arm x≠d) : flag (retain p M d x)=0 :=
      markOff (fun u => u.1 ⟨a,e⟩)
    have := markLim (¬M x)
    cases k : p.arm x <;>
      simp only [k] at q
    · have := q .vert (by intro h;cases h)
      have := q .up (by intro h;cases h)
      have := q .down (by intro h;cases h)
      omega
    · have := q .hori (by intro h;cases h)
      have := q .up (by intro h;cases h)
      have := q .down (by intro h;cases h)
      omega
    · have := q .hori (by intro h;cases h)
      have := q .vert (by intro h;cases h)
      have := q .down (by intro h;cases h)
      omega
    · have := q .hori (by intro h;cases h)
      have := q .vert (by intro h;cases h)
      have := q .up (by intro h;cases h)
      omega
  rw [markOn a]
  by_cases t : noTip p M x
  · have : hitBy p M x=0 := markOff (fun k => k.2 t)
    omega
  have : hitBy p M x≤1 := (markLim _).2
  by_cases e : incoming p M .up x
  · have : flag (retain p M .down x)=0 :=
      markOff (fun k => k.2 ⟨.inr rfl,e⟩)
    omega
  have : flag (retain p M .up x)=0 :=
    markOff (fun k => k.2 ⟨.inl rfl,Classical.byContradiction fun u => t ⟨e,u⟩⟩)
  omega

noncomputable def delta (d : Dir) (f : Square → Int) (x : Square) :=
  f (walk x d 1)-f x

noncomputable def plusPot (p : Table) (M : Square → Prop) (x : Square) :=
  value true (retain p M .up) .up x - jump M .hori (walk x .up (-1)) -
    jump M .vert (walk x .up (-1))

noncomputable def minusPot (p : Table) (M : Square → Prop) (x : Square) :=
  value true (retain p M .down) .down x - jump M .hori (walk x .down (-1)) +
    jump M .vert x

theorem plusLim (u : Closed (loss lines) I) (v : committed I M p false) (x : Square) :
    -2≤plusPot p M x ∧ plusPot p M x≤8 := by
  have := valueLim u (loaded u v .up) true x
  have j (d) (y) : 0≤jump M d y ∧ jump M d y≤1 := markLim _
  have := j .hori (walk x .up (-1))
  have := j .vert (walk x .up (-1))
  unfold plusPot;omega

theorem minusLim (u : Closed (loss lines) I) (v : committed I M p false) (x : Square) :
    -1≤minusPot p M x ∧ minusPot p M x≤9 := by
  have := valueLim u (loaded u v .down) true x
  have j (d) (y) : 0≤jump M d y ∧ jump M d y≤1 := markLim _
  have := j .hori (walk x .down (-1))
  have := j .vert x
  unfold minusPot;omega

set_option maxHeartbeats 1000000 in
theorem divergenceStrong (u : Closed (loss lines) I) (v : committed I M p false) (x : Square) :
    2+5*hitBy p M x ≤ 17*flag (¬M x) +
      delta .hori (value false (retain p M .hori) .hori) x +
      delta .vert (value false (retain p M .vert) .vert) x +
      delta .up (plusPot p M) x + delta .down (minusPot p M) x := by
  have a := invoice p M x
  have b := capacity p M x
  have : 0≤hitBy p M x := (markLim _).1
  have := Int.le_trans (jumpPays u v (d:=.hori) (by simp [slash]) x) (localCost u (loaded u v _) _ _)
  have := Int.le_trans (jumpPays u v (d:=.vert) (by simp [slash]) x) (localCost u (loaded u v _) _ _)
  have := Int.le_trans (needPays u v (d:=.up) (.inl rfl) x) (localCost u (loaded u v _) _ _)
  have := Int.le_trans (needPays u v (d:=.down) (.inr rfl) x) (localCost u (loaded u v _) _ _)
  unfold delta plusPot minusPot
  simp only [addWalk,show (1:Int)+ -1=0 by decide,stay]
  omega

theorem divergence (u : Closed (loss lines) I) (v : committed I M p false) (x : Square) :
    2 ≤ 17*flag (¬M x) +
      delta .hori (value false (retain p M .hori) .hori) x +
      delta .vert (value false (retain p M .vert) .vert) x +
      delta .up (plusPot p M) x + delta .down (minusPot p M) x := by
  have := divergenceStrong u v x
  have : 0≤hitBy p M x := (markLim _).1
  omega

#print axioms capacity
#print axioms divergence
end Threats.Density

