import Perp
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {o : Square} {r : Bool}

theorem freeNeighbour (c : Closed (loss lines) I) (h : committed I M p false)
    (k : tight p M o) (d : Dir) :
    ∃ r, ¬ M (pos ⟨o,d,r⟩ 1) := by
  obtain ⟨r,t⟩ := adjacent c h (fun z => nomatch z) k d
  let s : Ray := ⟨o,d,r⟩
  refine ⟨r,?_⟩
  intro u
  have g : p.arm (pos s 1)=d := Classical.byContradiction (fun e => t ⟨u,e⟩)
  have eq : coord d (p.tip (pos s 1))=coord d o := by
    have y := p.inline (pos s 1)
    rw [g] at y
    exact y.symm.trans (same s 1)
  rcases near s 1 _ (p.step _) eq with a | a
  · have w : slot p M s 2 := by
      rintro ⟨m,n⟩
      apply n
      have e : p.tip (pos s 1)=pos s 2 := a
      have b := turnsBack c h u (e.symm ▸ m : M (p.tip (pos s 1)))
      rw [e] at b
      exact b.trans g
    have b := k.2 d r 1 2 (by decide) (by decide) (by decide) (by decide) t w
    omega
  exact noIncoming c h k u (a.trans (zero s))

#print axioms freeNeighbour
end Threats.Density

