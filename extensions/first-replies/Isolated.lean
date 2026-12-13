import Axial
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {pure : Bool} {s : Ray} {o : Square} {d : Dir}

def thin (p : Table) (M : Square → Prop) (s : Ray) :=
  ∀ i j, 1≤i → i≤5 → 1≤j → j≤5 → slot p M s i → slot p M s j → i=j

def tight (p : Table) (M : Square → Prop) (o : Square) :=
  ¬ M o ∧ ∀ d r, thin p M ⟨o,d,r⟩

theorem spare (c : Closed (loss lines) I) (h : committed I M p pure)
    (inj : pure=true → oneToOne p M) (s : Ray) (k : thin p M s)
    (z : ¬slot p M s 1) :
    ∃ a, 2≤a ∧ a≤5 ∧ ∀ j, 1≤j → j≤5 → j≠a → ¬slot p M s j := by
  have e : ∃ a, 1≤a ∧ a≤5 ∧ slot p M s a := by
    obtain ⟨i,j,x,u,y,v,n,b,f⟩ := twoSlots c h inj s
    by_cases l : i=0
    · exact ⟨j,by omega,v,f⟩
    exact ⟨i,by omega,u,b⟩
  obtain ⟨a,l,r,b⟩ := e
  have ne : a≠1 := fun k => z (k ▸ b)
  exact ⟨a,by omega,r,fun j x y w t => w (k j a x y l r t b)⟩

theorem adjacent (c : Closed (loss lines) I) (h : committed I M p pure)
    (inj : pure=true → oneToOne p M) (k : tight p M o) (d : Dir) :
    ∃ r, slot p M ⟨o,d,r⟩ 1 := by
  apply Classical.byContradiction
  intro none
  let s : Ray := ⟨o,d,false⟩
  obtain ⟨a,u,v,j⟩ := spare c h inj s (k.2 d false) (fun f => none ⟨false,f⟩)
  obtain ⟨b,y,z,e⟩ := spare c h inj _ (k.2 d true) (fun f => none ⟨true,f⟩)
  let S := fun i : Int => -5≤i ∧ i≤5 ∧ i≠0 ∧ i≠a ∧ i≠ -b
  have m (i) (t : S i) : ¬slot p M s i := by
    unfold S at t
    by_cases w : i>0
    · exact j i w t.2.1 t.2.2.2.1
    have q := e (-i) (by omega) (by omega) (by omega)
    simpa [slot,pos,s] using q
  obtain ⟨q,vq,f⟩ := prepare c h inj s S (fun i t => ⟨t.1,t.2.1,m i t⟩)
  obtain ⟨r,w,t⟩ := c.play _ vq _ (vacant f m 0 (by simp [S]))
  have used (i) (u : S i) := keeps t _ (f.1 i u)
  have x := must c w s (-5) (-b) (by
    intro i l r n
    by_cases b : i=0
    · subst i; exact t.attack
    exact used i (by unfold S; omega))
  have y := must c w s (-1) a (by
    intro i l r n
    by_cases b : i=0
    · subst i; exact t.attack
    exact used i (by unfold S; omega))
  have eq := t.unique _ _ ⟨vacant f m (-b) (by simp [S]),x⟩ ⟨vacant f m a (by simp [S]),y⟩
  have := different s _ _ eq
  omega

#print axioms adjacent
end Threats.Density

