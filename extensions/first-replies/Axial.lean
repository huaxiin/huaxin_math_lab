import Ray
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {pure : Bool} {s : Ray}

def ready (p : Table) (s : Ray) (S : Int → Prop) (q : Board Square) :=
  (∀ i, S i → q (pos s i)=black) ∧
  (∀ z, (∀ i, S i → z≠pos s i ∧ z≠p.tip (pos s i)) → q z=free)

theorem prepare (c : Closed (loss lines) I)
    (h : committed I M p pure) (inj : pure=true → oneToOne p M)
    (s : Ray) (S : Int → Prop) (v : ∀ i, S i → -5≤i ∧ i≤5 ∧ ¬ slot p M s i) :
    ∃ q, I q ∧ ready p s S q := by
  classical
  let f (i : Nat) := pos s ((i:Int)-5)
  let l := (List.range 11).filter fun (i : Nat) => decide (S ((i:Int)-5))
  let t := l.map f
  have id (x) : x ∈ t ↔ ∃ i, S i ∧ x=pos s i := by
    constructor
    · intro r
      obtain ⟨j,w,e⟩ := List.mem_map.mp r
      exact ⟨_,of_decide_eq_true (List.mem_filter.mp w).2,e.symm⟩
    rintro ⟨i,b,rfl⟩
    have r := v i b
    have same : ((i+5).toNat : Int)-5=i := by omega
    refine List.mem_map.mpr ⟨(i+5).toNat,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
    · exact decide_eq_true (same.symm ▸ b : S (↑(i+5).toNat-5))
    exact congrArg (pos s) same
  have nd : t.Nodup := by
    apply quotaMap f l (List.nodup_range.sublist List.filter_sublist)
    intro i _ j _ e
    have r := different s ((i:Int)-5) ((j:Int)-5) e
    omega
  have ax (x) (m : x ∈ t) : coord s.d x=coord s.d s.base := by
    obtain ⟨i,_,rfl⟩ := (id _).mp m
    exact same s i
  have use (x) (m : x ∈ t) : M x ∧ cross p s.d x := by
    obtain ⟨i,b,rfl⟩ := (id _).mp m
    exact Classical.byContradiction (v i b).2.2
  obtain ⟨q,u,w,y⟩ := fillExact c h inj _ t nd ax use
  refine ⟨q,u,fun i r => w _ ((id _).mpr ⟨i,r,rfl⟩),?_⟩
  intro z r
  apply y
  intro x j
  obtain ⟨i,f,rfl⟩ := (id _).mp j
  exact r i f

theorem vacant {S : Int → Prop} {q : Board Square}
    (v : ready p s S q) (a : ∀ i, S i → ¬slot p M s i)
    (j : Int) (n : ¬ S j) : q (pos s j)=free := by
  apply v.2
  intro i h
  refine ⟨fun e => n ((different s j i e).symm ▸ h),?_⟩
  intro e
  have b : M (pos s i) ∧ cross p s.d (pos s i) := Classical.byContradiction (a i h)
  exact outside b.2 ((same s i).trans ((same s j).symm.trans (congrArg _ e)))

/-- On every open six at least two sites are not committed transversely. -/
theorem twoSlots (c : Closed (loss lines) I) (h : committed I M p pure)
    (inj : pure=true → oneToOne p M) (s : Ray) :
    ∃ i j, 0≤i ∧ i≤5 ∧ 0≤j ∧ j≤5 ∧ i≠j ∧ slot p M s i ∧ slot p M s j := by
  apply Classical.byContradiction
  intro none
  have spare : ∃ a, 0≤a ∧ a≤5 ∧ ∀ j, 0≤j → j≤5 → j≠a → ¬slot p M s j := by
    by_cases b : ∃ i, 0≤i ∧ i≤5 ∧ slot p M s i
    · obtain ⟨i,l,r,f⟩ := b
      exact ⟨i,l,r,fun j e w n v => none ⟨i,j,l,r,e,w,Ne.symm n,f,v⟩⟩
    exact ⟨0,by decide,by decide,fun j e w _ v => b ⟨j,e,w,v⟩⟩
  obtain ⟨a,l,r,k⟩ := spare
  let S := fun i : Int => 0≤i ∧ i≤5 ∧ i≠a
  have m (i) (t : S i) := k i t.1 t.2.1 t.2.2
  obtain ⟨q,v,f⟩ := prepare c h inj s S (fun i t =>
    ⟨by have z := t.1; omega,t.2.1,m i t⟩)
  exact openSix c v s a l r (fun i u b z => f.1 i ⟨u,b,z⟩)
    (vacant f m a (by simp [S])) (vacant f m (-1) (by unfold S;omega))
    (vacant f m 6 (by unfold S;omega))

#print axioms prepare
#print axioms twoSlots
end Threats.Density

