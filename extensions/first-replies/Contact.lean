import Tight
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {o x y z : Square} {d e : Dir} {q r : Board Square}

def incoming (p : Table) (M : Square → Prop) (e : Dir) (o : Square) :=
  ∃ x, M x ∧ p.tip x=o ∧ p.arm x=e

def slash (d : Dir) := d=.up ∨ d=.down

def retain (p : Table) (M : Square → Prop) (d : Dir) (x : Square) :=
  ¬ (M x ∧ cross p d x) ∧ ¬(slash d ∧ incoming p M (across d) x)

theorem alongTip (h : committed I M p false) (w : incoming p M e o)
    (v : ∀ z, coord e z = coord e o → q z=free) (t : Turn q o r) (u : I r) :
    ∃ j, coord e j=coord e o ∧ New q r j := by
  obtain ⟨x,m,b,g⟩ := w
  subst o e
  obtain ⟨j,a,f⟩ := turnAtTip h m (v x (p.inline x)) (by
    intro i k
    have a := v i (k.symm.trans (p.inline x))
    exact ⟨by simp [a],fun _ => a⟩) t u
  exact ⟨j,a.symm.trans (p.inline x),f⟩

theorem oneDirection (c : Closed (loss lines) I) (h : committed I M p false)
    (v : incoming p M d o) (w : incoming p M e o) : d=e := by
  obtain ⟨q,i,t⟩ := c.play _ c.empty o rfl
  obtain ⟨j,k,b⟩ := alongTip h v (fun _ _ => rfl) t i
  obtain ⟨l,s,a⟩ := alongTip h w (fun _ _ => rfl) t i
  have eq := t.unique _ _ b a
  subst l
  apply Classical.byContradiction
  intro n
  have f := pointByTwo _ _ n k s
  subst j
  cases t.attack.symm.trans b.2

theorem acrossNe (d : Dir) : across d ≠ d := by cases d <;> simp [across]

theorem dest (c : Closed (loss lines) I) (h : committed I M p false)
    (m : M x) : retain p M (p.arm x) (p.tip x) := by
  refine ⟨fun k => k.2 (turnsBack c h m k.1),fun k => acrossNe (p.arm x) ?_⟩
  exact oneDirection c h k.2 ⟨x,m,rfl,rfl⟩

theorem marked (c : Closed (loss lines) I) (h : committed I M p false)
    (m : M x) : retain p M (p.arm x) x := by
  refine ⟨fun k => k.2 rfl,?_⟩
  rintro ⟨_,y,u,r,t⟩
  subst x
  exact acrossNe _ (t.symm.trans (turnsBack c h u m).symm)

theorem separated (d : Dir) (w : slash d) (k : coord d x=coord d y)
    (n : x≠y) (m : unit x z) (a : coord d x≠coord d z) :
    coord (across d) z≠coord (across d) y := by
  obtain ⟨_,u⟩ := m
  rcases w with rfl | rfl <;>
    simp only [ne_eq,Prod.ext_iff,coord,across] at k n a ⊢ <;> omega

#print axioms oneDirection
#print axioms dest
#print axioms separated
end Threats.Density

