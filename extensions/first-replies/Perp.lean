import Isolated
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {o x : Square} {r : Bool}

def across : Dir → Dir
  | .hori => .vert
  | .vert => .hori
  | .up => .down
  | .down => .up

theorem apart (o : Square) (d : Dir) (r : Bool) (i : Int) (a : 2≤i) :
    let x := pos ⟨o,across d,r⟩ i
    coord d o≠coord d x ∧ ∀ z, unit x z → coord d o≠coord d z := by
  cases d <;> cases r <;> simp only [coord,pos,across,walk,ite_true,ite_false,
    Bool.false_eq_true,unit] <;> constructor
  all_goals first | omega | (intro z u; omega)

theorem tipSlack (c : Closed (loss lines) I) (h : committed I M p false)
    (u : M x) (e : p.tip x=o) (r : Bool) :
    let s : Ray := ⟨o,across (p.arm x),r⟩
    slot p M s 1 → ¬thin p M s := by
  intro s v k
  let S := fun j : Int => 2≤j ∧ j≤5
  have a (j) (t : S j) : ¬slot p M s j := by
    obtain ⟨b,f⟩ := t
    intro w
    have := k 1 j (by decide) (by decide) (by omega) f v w
    omega
  obtain ⟨q,b,f⟩ := prepare c h (fun z => nomatch z) s S
    (fun j t => ⟨by have g := t.1; omega,t.2,a j t⟩)
  have m : coord (p.arm x) x=coord (p.arm x) o := e ▸ p.inline x
  have blank (j) (v : onRay p x j) : q j=free := by
    apply f.2
    intro i w
    have y := apart o (p.arm x) r i w.1
    exact ⟨fun t => y.1 (m.symm.trans (v.trans (congrArg _ t))),
      fun t => y.2 _ (p.step _) (m.symm.trans (v.trans (congrArg _ t)))⟩
  obtain ⟨z,w,t⟩ := c.play _ b _ (blank _ (p.inline x))
  obtain ⟨j,y,g⟩ := turnAtTip h u (blank x rfl)
    (fun i k => ⟨by simp [blank i k],fun _ => blank i k⟩) t w
  have hit : pos s 0=p.tip x := (zero s).trans e.symm
  have free' (i : Int) (n : i≠0) (l : ¬S i) : z (pos s i)=free := by
    have ni : pos s i ≠ p.tip x := fun u => n (different s _ _ (u.trans hit.symm))
    have nj : pos s i ≠ j := by
      intro h
      have eq : coord (p.arm x) o=coord (p.arm x) (pos s i) :=
        m.symm.trans (y.trans (congrArg _ h.symm))
      have : pos s i=o := pointByTwo _ _ (show across (p.arm x)≠p.arm x from
        by cases p.arm x <;> simp [across]) (same s i) eq.symm
      exact ni (this.trans e.symm)
    exact (unchanged t g ni nj).trans (vacant f a i l)
  apply openSix c w s 1 (by decide) (by decide) _
    (free' 1 (by decide) (by unfold S;omega))
    (free' (-1) (by decide) (by unfold S;omega))
    (free' 6 (by decide) (by unfold S;omega))
  intro i l u n
  by_cases b : i=0
  · subst i; rw [hit]; exact t.attack
  exact keeps t _ (f.1 i ⟨by omega,u⟩)

theorem noIncoming (c : Closed (loss lines) I) (h : committed I M p false)
    (k : tight p M o) (u : M x) : p.tip x≠o := by
  intro e
  obtain ⟨r,t⟩ := adjacent c h (fun z => nomatch z) k (across (p.arm x))
  exact tipSlack c h u e r t (k.2 _ _)

#print axioms noIncoming
end Threats.Density

