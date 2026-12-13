import Flex
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet Program
variable {I : Board Square → Prop} {M : Square → Prop} {p : Square → Square}
variable {Z : Square → Square → Prop} {d : Dir}

def localTip (p : Square → Square) (M : Square → Prop) (d : Dir) (x : Square) :=
  ¬M x ∨ (p x≠x ∧ coord d (p x) = coord d x)

theorem lineLoad (u : Closed (loss lines) I) (v : conforms I M p Z)
    (w : ∀ y, Z y y ∧ Z y (p y)) (ord : ∀ A, axes A → orderable M p Z A) (d : Dir) :
    loadable I (localTip p M d) d := by
  intro x
  let f (i : Nat) := walk x d ((i:Int)-6)
  let l := (List.range 13).map f
  have n : l.Nodup := by
    apply quotaMap f _ List.nodup_range
    intro i _ j _ e
    have := different (lane x d) ((i:Int)-6) ((j:Int)-6) e
    omega
  have m (y) (w : y ∈ l) : coord d y=coord d x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp w
    exact same (lane x d) ((i:Int)-6)
  let A := fun y => coord d y=coord d x
  obtain ⟨q,h,t⟩ := Program.prepare u.empty v w (ord A ⟨d,_,rfl⟩) n m
  refine ⟨q,h,?_⟩
  intro i a b
  have k : walk x d i ∈ l := by
    refine List.mem_map.mpr ⟨(i+6).toNat,List.mem_range.mpr (by omega),?_⟩
    exact congrArg (walk x d) (show (↑(i+6).toNat:Int)-6=i from by omega)
  have e := m _ k
  have eq : localTip p M d (walk x d i) ↔ retains M p A (walk x d i) := by
    simp [localTip,retains,A,e]
  rw [eq]
  exact t _ k

theorem tipCapacity (p : Square → Square) (M : Square → Prop) (x : Square) :
    flag (localTip p M .hori x)+flag (localTip p M .vert x)+
    flag (localTip p M .up x)+flag (localTip p M .down x) ≤ 1+3*flag (¬M x) := by
  have g (d) := markLim (localTip p M d x)
  have := g .hori
  have := g .vert
  have := g .up
  have := g .down
  by_cases m : M x
  case neg => rw [markOn m];omega
  have := markLim (¬M x)
  have exc (d e : Dir) (n : d≠e) : flag (localTip p M d x)+flag (localTip p M e x)≤1 := by
    have := g d
    have := g e
    by_cases b : localTip p M d x
    · have r : ¬ localTip p M e x := by
        intro a
        have i := b.resolve_left (fun k => k m)
        exact i.1 (pointByTwo _ _ n i.2 (a.resolve_left (fun k => k m)).2)
      rw [markOff r];omega
    rw [markOff b];omega
  have := exc .hori .vert (by intro e;cases e)
  have := exc .hori .up (by intro e;cases e)
  have := exc .hori .down (by intro e;cases e)
  have := exc .vert .up (by intro e;cases e)
  have := exc .vert .down (by intro e;cases e)
  have := exc .up .down (by intro e;cases e)
  by_cases h : flag (localTip p M .hori x)=1
  · omega
  by_cases k : flag (localTip p M .vert x)=1 <;> omega

theorem weakOrder (p : Table) (M : Square → Prop) (inj : oneToOne p M)
    (A : Square → Prop) (ax : axes A) : orderable M p.tip (onRay p) A := by
  obtain ⟨d,a,rfl⟩ := ax
  intro s n m t
  have line (x) (i : x ∈ s) : coord d x=a := m x i
  have cr (x) (i : x ∈ s) : cross p d x := by
    intro e
    have r : coord d (p.tip x) ≠ a := (t x i).2.resolve_left (p.step x).1.symm
    have f := p.inline x
    rw [e] at f
    exact r (f.symm.trans (line x i))
  have v : Flight p d s :=
    ⟨fun x i y j => (line x i).trans (line y j).symm,cr,
      fun x i y j e => inj _ (t x i).1 _ (t y j).1 e⟩
  obtain ⟨l,r,w⟩ := schedule v n
  refine ⟨l,r,withDistinct (r.symm.nodup n) w ?_⟩
  intro x i y j ne b
  exact ⟨offRay ne (v.line x (r.subset i) y (r.subset j)) (cr y (r.subset j)),b⟩

#print axioms lineLoad
#print axioms tipCapacity
#print axioms weakOrder
end Threats.Density

