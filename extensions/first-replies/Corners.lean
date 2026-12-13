import Label
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}
variable {x : Square} {d : Dir}

/-- Two free-to-switch cells separated by a single site. -/
noncomputable def jump (M : Square → Prop) (d : Dir) (x : Square) :=
  flag (¬M x ∧ ¬M (walk x d 2))

noncomputable def need (p : Table) (M : Square → Prop) (d : Dir) (x : Square) :=
  flag (¬M x ∧ noTip p M x ∧ absent M d x)

noncomputable def hitBy (p : Table) (M : Square → Prop) (x : Square) :=
  flag (¬M x ∧ ¬noTip p M x)

theorem jumpPays (u : Closed (loss lines) I) (v : committed I M p false) (w : ¬slash d)
    (x : Square) : 2*jump M d x≤ cost false (retain p M d) d x := by
  have r (y) (b : ¬M y) : retain p M d y := ⟨fun e => b e.1,fun e => w e.1⟩
  unfold jump
  by_cases k : ¬M x ∧ ¬M (walk x d 2)
  · rw [markOn k, paidTwo u (loaded u v d) (r _ k.1) (r _ k.2)]
    decide
  rw [markOff k,Int.mul_zero]
  exact nonnegCost _ _ _ _

theorem needPays (u : Closed (loss lines) I) (v : committed I M p false) (w : slash d)
    (x : Square) : need p M d x≤cost true (retain p M d) d x := by
  unfold need
  by_cases k : ¬M x ∧ noTip p M x ∧ absent M d x
  · rw [markOn k,paidMissing u v w k.2.1 k.1 k.2.2]
    decide
  rw [markOff k]
  exact nonnegCost _ _ _ _

theorem corner (M : Square → Prop) (x : Square) (a : ¬ absent M .up x)
    (b : ¬ absent M .down x) :
    1≤jump M .hori (walk x .down (-1))+jump M .hori (walk x .up (-1))+
      jump M .vert (walk x .down 1)+jump M .vert (walk x .up (-1)) := by
  have ha : ¬M (walk x .up (-1)) ∨ ¬M (walk x .up 1) := by
    by_cases k : M (walk x .up (-1))
    · exact .inr fun e => a ⟨k,e⟩
    exact .inl k
  have hb : ¬M (walk x .down (-1)) ∨ ¬M (walk x .down 1) := by
    by_cases k : M (walk x .down (-1))
    · exact .inr fun e => b ⟨k,e⟩
    exact .inl k
  have g (d : Dir) (y : Square) : 0≤jump M d y := (markLim _).1
  have := g .hori (walk x .down (-1))
  have := g .hori (walk x .up (-1))
  have := g .vert (walk x .down 1)
  have := g .vert (walk x .up (-1))
  have on (y z : Square) (m : ¬M y) (n : ¬M z) (d : Dir) (t : walk y d 2=z) :
      jump M d y=1 := markOn ⟨m,t.symm ▸ n⟩
  rcases ha with c|c <;> rcases hb with e|e
  · have := on _ _ c e .vert (by apply Prod.ext <;> simp [walk] <;> omega)
    omega
  · have := on _ _ c e .hori (by apply Prod.ext <;> simp [walk] <;> omega)
    omega
  · have := on _ _ e c .hori (by apply Prod.ext <;> simp [walk] <;> omega)
    omega
  have := on _ _ e c .vert (by apply Prod.ext <;> simp [walk] <;> omega)
  omega

theorem invoice (p : Table) (M : Square → Prop) (x : Square) :
    flag (¬M x) ≤ hitBy p M x + need p M .up x + need p M .down x +
      (jump M .hori (walk x .down (-1))+jump M .hori (walk x .up (-1))+
      jump M .vert (walk x .down 1)+jump M .vert (walk x .up (-1))) := by
  have g (d : Dir) (y : Square) : 0≤jump M d y := (markLim _).1
  have := g .hori (walk x .down (-1))
  have := g .hori (walk x .up (-1))
  have := g .vert (walk x .down 1)
  have := g .vert (walk x .up (-1))
  have n (d : Dir) : 0≤need p M d x := (markLim _).1
  have := n .up
  have := n .down
  have : 0≤hitBy p M x := (markLim _).1
  by_cases u : ¬ M x
  case neg => rw [markOff u];omega
  rw [markOn u]
  by_cases v : noTip p M x
  case neg =>
    have e : hitBy p M x=1 := markOn ⟨u,v⟩
    omega
  by_cases a : absent M .up x
  · have e : need p M .up x=1 := markOn ⟨u,v,a⟩
    omega
  by_cases b : absent M .down x
  · have e : need p M .down x=1 := markOn ⟨u,v,b⟩
    omega
  have := corner M x a b
  omega

#print axioms invoice
end Threats.Density

