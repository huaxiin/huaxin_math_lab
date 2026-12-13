import OnePlay
open Relay Relay.Mark
namespace Threats.Colours
open Correlation
universe u
variable {X : Type u}
variable {bad I : Board X → Prop} {a b z u v : X}
variable {p q : Board X}

def triple (I : Board X → Prop) (a z u : X) :=
  ∀ p, I p → p a=black → p z=black → p u≠black

theorem third (c : Closed bad I) (k : triple I a z u)
    (h : I p) (f : p a=black) (g : p z=black) : p u=white := by
  cases w : p u with
  | white => rfl
  | black => exact (k p h f g w).elim
  | free =>
    obtain ⟨t,l,m⟩ := c.play _ h u w
    exact (k _ l (keeps m a f) (keeps m z g) m.attack).elim

theorem afterPair (t : Turn (fun _ => free) a p) (h : p b=white) (x : X) :
    p x=free ↔ x≠a ∧ x≠b := by
  constructor
  · intro r
    constructor
    · rintro rfl
      cases r.symm.trans t.attack
    · rintro rfl
      cases r.symm.trans h
  rintro ⟨q,r⟩
  exact (t.rest x q).resolve_right (fun w => r (t.unique _ _ w ⟨rfl,h⟩))

/-- Two histories of one round. The set of free cells is the same.
    Both possible answers are still available. Attacking z now forces
    the two different answers even if White may use any other cell. -/
theorem swap (c : Closed bad I) (ab : excludes I a b)
    (azu : triple I a z u) (bzv : triple I b z v)
    (za : z≠a) (zb : z≠b) (ua : u≠a) (ub : u≠b) (va : v≠a) (vb : v≠b)
    (uv : u≠v)
    (h : I p) (l : I q) (P : Turn (fun _ => free) a p) (Q : Turn (fun _ => free) b q) :
    p b=white ∧ q a=white ∧ (∀ x, p x=free ↔ q x=free) ∧
    p z=free ∧ q z=free ∧ p u=free ∧ p v=free ∧ q u=free ∧ q v=free ∧ u≠v ∧
    (∀ f, I f → Turn p z f → New p f u) ∧
    (∀ f, I f → Turn q z f → New q f v) := by
  have i := forced c ab h P.attack
  have j := forced c (flip ab) l Q.attack
  have F := afterPair P i
  have G := afterPair Q j
  have r : ∀ x, p x=free ↔ q x=free := fun x => by rw [F,G,and_comm]
  have A := (F z).mpr ⟨za,zb⟩
  have B := (F u).mpr ⟨ua,ub⟩
  have C := (F v).mpr ⟨va,vb⟩
  exact ⟨i,j,r,A,(r z).mp A,B,C,(r u).mp B,(r v).mp C,uv,
    fun f g t => ⟨B,third c azu g (keeps t a P.attack) t.attack⟩,
    fun f g t => ⟨(r v).mp C,third c bzv g (keeps t b Q.attack) t.attack⟩⟩

/-- Apply the row totals after summing over disjoint groups.
    r counts groups with a forced change, k their total size.
    The per-group geometric estimates are checked separately. -/
theorem totals (h n r k : Int)
    (a : h=7 ∨ h=8 ∨ h=9)
    (d : Int) (low : d=if h=7 then 948*n-4572 else if h=8 then 200*n-984 else 243*n-1098)
    (hr : d ≤ if h=7 then 924*n+162*r else if h=8 then 186*n+18*r else 222*n+18*r)
    (hk : d ≤ if h=7 then 924*n+27*k else if h=8 then 186*n+3*k else 222*n+3*k) :
    (h=7 → 4*n ≤ 27*r+762 ∧ 8*n ≤ 9*k+1524) ∧
    (h=8 → 7*n ≤ 9*r+492 ∧ 14*n ≤ 3*k+984) ∧
    (h=9 → 7*n ≤ 6*r+366 ∧ 7*n ≤ k+366) := by
  rcases a with e|e|e <;> subst h <;> simp at * <;> omega

#print axioms swap
#print axioms totals
end Threats.Colours

