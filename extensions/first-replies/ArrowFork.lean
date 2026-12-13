import ArrowGame
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation
variable {p : Table} {G : List Square} {d : Dir} {x y : Square}

theorem abandon {q : Board Square} {n : Nat} (e : Turn (fun _ => free) (p.tip x) q)
    (m : x ∈ G) (a : quiet p false x q) : Press p false G d (n+1) q := by
  have f : q x=free :=
    (e.rest x (p.step x).1).resolve_right fun t => (a x rfl).1 t.2
  apply Press.strike x (.inl m) f
  intro r _ v
  exact False.elim (v ⟨m,a,fun t => by cases e.attack.symm.trans t.1⟩)

/-- If the two tips are identical, first take that tip. The reply can
    introduce white on at most one of the two distinct carriers. -/
theorem shared (mx : x ∈ G) (my : y ∈ G) (n : x≠y)
    (a : coord d x=coord d y) (k : cross p d y) (e : p.tip x=p.tip y) (b : Nat) :
    Press p false G d (b+2) (fun _ => free) := by
  apply Press.strike (p.tip x) (.inr ⟨x,mx,rfl⟩) rfl
  intro q t _
  by_cases v : ∃ i, onRay p x i ∧ q i=white
  · obtain ⟨i,ix,wi⟩ := v
    have z : quiet p false y q := by
      intro j jy
      refine ⟨?_,by simp⟩
      intro wj
      have h := t.unique i j ⟨rfl,wi⟩ ⟨rfl,wj⟩
      subst j
      have f := commonTip n a k e i ix jy
      subst i
      cases t.attack.symm.trans wi
    rw [e] at t
    exact abandon t my z
  exact abandon t mx (fun i r => ⟨fun w => v ⟨i,r,w⟩,by simp⟩)

def injectiveOn (p : Table) (s : List Square) :=
  ∀ x ∈ s, ∀ y ∈ s, x≠y → p.tip x ≠ p.tip y

theorem attackLine (p : Table) (pure : Bool) (d : Dir)
    (G : List Square) (z : Square) (m : z ∈ G)
    (rds : Nat) (size : 2≤rds) (w : G.length=rds+1) (n : G.Nodup)
    (line : ∀ x ∈ G, ∀ y ∈ G, coord d x=coord d y)
    (v : ∀ x ∈ G, x≠z → cross p d x)
    (i : pure=true → injectiveOn p G) :
    Press p pure G d rds (fun _ => free) := by
  let s := G.erase z
  have sub : s ⊆ G := fun {_} r => List.mem_of_mem_erase r
  have no : z ∉ s := List.Nodup.not_mem_erase n
  have all (b) (_ : b ∈ G) (t : b≠z) : b ∈ G ↔ b ∈ s :=
    (List.mem_erase_of_ne t).symm
  have on (b) (r : b ∈ s) : cross p d b :=
    v b (sub r) (fun h => no (h ▸ r))
  by_cases ok : injectiveOn p s
  · have f : Flight p d s :=
      ⟨fun x h y g => line x (sub h) y (sub g),on,ok⟩
    have r := distinctAttack f (n.erase z) sub line m no
      (fun b e t => (all b e t).mp e) pure
    rw [show s.length=rds by simp [s,List.length_erase_of_mem m,w]] at r
    exact r
  have l : pure=false := by
    cases pure
    · rfl
    exact False.elim (ok fun x h y g => i rfl x (sub h) y (sub g))
  subst pure
  have err : ∃ a ∈ s, ∃ b ∈ s, a≠b ∧ p.tip a=p.tip b := by
    apply Classical.byContradiction
    intro none
    exact ok fun a u b r j t => none ⟨a,u,b,r,j,t⟩
  obtain ⟨a,u,b,r,j,t⟩ := err
  have y := shared (sub u) (sub r) j (line _ (sub u) _ (sub r)) (on b r) t (rds-2)
  rwa [show rds-2+2=rds by omega] at y

#print axioms shared
#print axioms attackLine
end Threats.Arrow

