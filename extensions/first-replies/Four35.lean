import Slack
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet Program
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}

theorem slotMap (p : Table) (M : Square → Prop) (s : Ray) (i : Int) :
    slot p M s i → localTip p.tip M s.d (pos s i) := by
  intro h
  by_cases v : M (pos s i)
  · have e : p.arm (pos s i)=s.d := Classical.byContradiction fun k => h ⟨v,k⟩
    have t := p.inline (pos s i)
    rw [e] at t
    exact .inr ⟨(p.step _).1.symm,t.symm⟩
  exact .inl v

theorem costly (u : Closed (loss lines) I) (v : committed I M p true) (j : oneToOne p M)
    (x : Square) (k : ¬M x) : ∃ d, extra (localTip p.tip M d) d x≠0 := by
  apply Classical.byContradiction
  intro no
  apply noTight u v j x
  refine ⟨k,?_⟩
  intro d r i t l a w g b f
  have z : extra (localTip p.tip M d) d x=0 := Classical.byContradiction fun h => no ⟨d,h⟩
  have ok := lineLoad u (obey v) (fun y => ⟨rfl,p.inline y⟩) (weakOrder p M j) d
  exact extraZero u ok (x:=x) (.inl k) z r i t l a w g (slotMap p M _ _ b) (slotMap p M _ _ f)

set_option maxHeartbeats 1000000 in
/-- The two-ray obstruction improves the blank-carrier bound. -/
theorem fourThirtyFifths (u : Closed (loss lines) I) (v : committed I M p true)
    (j : oneToOne p M) (a b : Int) (m n : Nat) :
    4*((m:Int)*n) ≤ 35*flexible M a b m n + 48*((m:Int)+n) := by
  let V := fun d => balance (localTip p.tip M d) d
  have ok := lineLoad u (obey v) (fun y => ⟨rfl,p.inline y⟩) (weakOrder p M j)
  have r (x : Square) : 4≤35*flag (¬M x)+delta .hori (V .hori) x+
      delta .vert (V .vert) x+delta .up (V .up) x+delta .down (V .down) x := by
    have all (d : Dir) : 0≤extra (localTip p.tip M d) d x ∧
        extra (localTip p.tip M d) d x=12*flag (localTip p.tip M d x)-4+delta d (V d) x :=
      extraLim u (ok d) x
    have := all .hori
    have := all .vert
    have := all .up
    have := all .down
    have := tipCapacity p.tip M x
    by_cases k : ¬M x
    · obtain ⟨d,h⟩ := costly u v j x k
      rw [markOn k] at *
      cases d <;> omega
    rw [markOff k] at *
    omega
  have z := boxMono a b m n (f:=fun _ => 4) r
  rw [boxConst] at z
  simp only [boxAdd,boxScale] at z
  have lim (d : Dir) (x) : -6≤V d x ∧ V d x≤10 := balanceLim u (ok d) x
  have := horizontal a b m n _ (lim .hori)
  have := vertical a b m n _ (lim .vert)
  have := rising a b m n _ (lim .up)
  have := falling a b m n _ (lim .down)
  unfold flexible
  omega


#print axioms costly
#print axioms fourThirtyFifths
end Threats.Density

