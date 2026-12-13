import Switches
import Critical
open Relay Relay.Mark
namespace Threats.Switch
open Rules E PortLift Correlation
universe u
variable {A : Type u} {L : List (A × Bool) → Prop}
variable {I : Board (A × E) → Prop}

def primed (p : Board (A × E)) (i : A) :=
  p (i,a)=white ∧ p (i,b)=black ∧ p (i,c)=black ∧ p (i,d)=free ∧
    p (i,e)=white ∧ p (i,f)=free

def fresh (p : Board (A × E)) (i : A) := ∀ j, p (i,j)=free

theorem forcedAt (k : Closed (loss (expansion L)) I) (p) (v : I p) (i : A)
    (g : List E) (h : g ∈ goals) (x : E)
    (r : ∀ j ∈ g, j≠x → p (i,j)=black) : p (i,x)=white := by
  cases z : p (i,x) with
  | white => rfl
  | black =>
    apply False.elim
    apply k.safe p v
    apply (equivalent L p).mpr
    refine .inl ⟨i,g,h,?_⟩
    intro j u
    by_cases w : j=x
    · exact w.symm ▸ z
    exact r j u w
  | free =>
    obtain ⟨q,vq,t⟩ := k.play p v _ z
    apply False.elim
    apply k.safe q vq
    apply (equivalent L q).mpr
    refine .inl ⟨i,g,h,?_⟩
    intro j u
    by_cases w : j=x
    · exact w.symm ▸ t.attack
    exact keeps t _ (r j u w)

theorem retained {X : Type u} {p q : Board X} {x y : X}
    (t : Turn p x q) (n : New p q y) (j : X) (u : j≠x) (v : j≠y) : q j=p j :=
  (t.rest j u).resolve_right (fun e => v (t.unique j y e n))

theorem prepare (k : Closed (loss (expansion L)) I) (p) (v : I p)
    (i : A) (h : fresh p i) :
    ∃ q, I q ∧ primed q i ∧ ∀ j : A, j≠i → ∀ x, q (j,x)=p (j,x) := by
  obtain ⟨q,w,t⟩ := k.play _ v (i,b) (h b)
  have qa : q (i,a)=white := by
    apply forcedAt k q w i [a,b] (by simp [goals])
    intro j r n
    have : j=b := by simpa [n] using r
    exact this.symm ▸ t.attack
  have fix := retained t (y:=(i,a)) ⟨h a,qa⟩
  have qc : q (i,c)=free := (fix _ (by simp) (by simp)).trans (h c)
  have qe : q (i,e)=free := (fix _ (by simp) (by simp)).trans (h e)
  obtain ⟨r,u,z⟩ := k.play _ w (i,c) qc
  have re : r (i,e)=white := by
    apply forcedAt k r u i [b,c,e] (by simp [goals])
    intro j n ne
    have m : j=b ∨ j=c := by simpa [ne] using n
    rcases m with rfl|rfl
    · exact keeps z _ t.attack
    exact z.attack
  have fix' := retained z (y:=(i,e)) ⟨qe,re⟩
  refine ⟨r,u,⟨(fix' (i,a) (by simp) (by simp)).trans qa,keeps z _ t.attack,
    z.attack,?_,re,?_⟩,?_⟩
  · exact (fix' (i,d) (by simp) (by simp)).trans
      ((fix _ (by simp) (by simp)).trans (h d))
  · exact (fix' (i,f) (by simp) (by simp)).trans
      ((fix _ (by simp) (by simp)).trans (h f))
  intro j ne x
  exact (fix' (j,x) (by simp [ne]) (by simp [ne])).trans
    (fix _ (by simp [ne]) (by simp [ne]))

theorem prepareFinite (k : Closed (loss (expansion L)) I) (s : List A) :
    ∃ p, I p ∧ ∀ i, (i ∈ s → primed p i) ∧ (i ∉ s → fresh p i) := by
  classical
  induction s with
  | nil => exact ⟨_,k.empty,fun i => ⟨by simp,fun _ _ => rfl⟩⟩
  | cons x s ih =>
    obtain ⟨p,v,h⟩ := ih
    by_cases e : x ∈ s
    · refine ⟨p,v,?_⟩
      intro i
      exact ⟨fun t => (h i).1 ((List.mem_cons.mp t).elim (fun r => r.symm ▸ e) id),
        fun t => (h i).2 (fun j => t (List.mem_cons_of_mem x j))⟩
    obtain ⟨q,w,u,z⟩ := prepare k _ v x ((h _).2 e)
    refine ⟨q,w,?_⟩
    intro i
    by_cases f : i=x
    · subst i; simp [u]
    simpa [primed,fresh,z _ f,f] using h i

#print axioms prepareFinite
end Threats.Switch

