import Grid
open Relay
namespace Threats.Correlation

private theorem quotaMap {X : Type} (f : Nat → X) (ns : List Nat)
    (n : ns.Nodup) (h : ∀ i ∈ ns, ∀ j ∈ ns, f i = f j → i=j) :
    (ns.map f).Nodup := by
  induction ns with
  | nil => exact List.nodup_nil
  | cons i ns ih =>
    obtain ⟨e,u⟩ := List.nodup_cons.mp n
    apply List.nodup_cons.mpr
    constructor
    · intro m
      obtain ⟨j,r,v⟩ := List.mem_map.mp m
      have eq := h j (List.mem_cons_of_mem i r) i List.mem_cons_self v
      exact e (eq ▸ r)
    exact ih u (fun a x b y => h a (List.mem_cons_of_mem i x) b (List.mem_cons_of_mem i y))

/-- At least four *unordered pairs* of the 100 windows are coupled.
    Removing up to three specified pairs still leaves a witness. -/
theorem fourPairs {bad : Board Square → Prop} {I : Board Square → Prop}
    (c : Closed bad I) (a b : Int) (g : defendedHere I a b)
    (banned : List (Nat × Nat)) (few : banned.length ≤ 3) :
    ∃ k l : Nat, k < 100 ∧ l < 100 ∧ k≠l ∧ (k,l) ∉ banned ∧ (l,k) ∉ banned ∧
      (∃ x, meet (deck a b k) (deck a b l) x) ∧ coupled I (deck a b k) (deck a b l) := by
  classical
  let W := deck a b
  have choose : ∀ k : Nat, ∃ x y : Square, k<100 →
      x ∈ W k ∧ y ∈ W k ∧ x ≠ y ∧ critical I (W k) x ∧ critical I (W k) y := by
    intro k
    by_cases h : k < 100
    · obtain ⟨x,y,t⟩ := twoCritical c (g _ h)
      exact ⟨x,y,fun _ => t⟩
    exact ⟨(0,0),(0,0),fun e => False.elim (h e)⟩
  obtain ⟨X,u⟩ := Classical.skolem.mp choose
  obtain ⟨Y,v⟩ := Classical.skolem.mp u
  let f (i : Nat) := if i%2=0 then X (i/2) else Y (i/2)
  have pick (i) (h : i < 200) :
      f i ∈ W (i/2) ∧ critical I (W (i/2)) (f i) := by
    obtain ⟨t,r,_,p,q⟩ := v (i/2) (by omega)
    unfold f
    split
    · exact ⟨t,p⟩
    exact ⟨r,q⟩
  have different (i j : Nat) (h : i < 200) (w : i/2 = j/2) (z : f i = f j) : i=j := by
    have n := (v (i/2) (by omega)).2.2.1
    unfold f at z
    rw [← w] at z
    split at z <;> split at z
    · omega
    · exact False.elim (n z)
    · exact False.elim (n z.symm)
    omega
  let key (e : Nat × Nat) := if X e.1 ∈ W e.2 then 2*e.1 else 2*e.1+1
  have block (i j : Nat) (h : i < 200) (w : i/2 ≠ j/2)
      (z : f i ∈ W (j/2)) : key (i/2,j/2) = i := by
    have t := pick i h
    have tag : X (i/2) ∈ W (j/2) ↔ i%2=0 := by
      constructor
      · intro e
        have m := deckSparse a b _ _ w _ t.1 z
        have b' := m.2.2 _ (v (i/2) (by omega)).1 e
        unfold f at b'
        split at b'
        · assumption
        exact False.elim ((v _ (by omega : i/2 < 100)).2.2.1 b')
      intro r
      simpa only [f,r,ite_true] using z
    simp only [key,tag]
    split <;> omega
  obtain ⟨js,nd,keep,tot⟩ := trim (List.range 200) (banned.map key) List.nodup_range
  have bd (i) (hi : i ∈ js) := List.mem_range.mp (keep _ hi).1
  have dup : ∃ i ∈ js, ∃ j ∈ js, f i = f j ∧ i≠j := by
    apply Classical.byContradiction
    intro no
    have clean := quotaMap f js nd fun i u j v e =>
      Classical.byContradiction fun n => no ⟨i,u,j,v,e,n⟩
    have sub : js.map f ⊆ rect a b := by
      intro p hp
      obtain ⟨i,r,rfl⟩ := List.mem_map.mp hp
      have k := bd i r
      exact inRect a b (i/2) (by omega) _ (pick i k).1
    have t := clean.length_le_of_subset sub
    simp only [rect,List.length_map,List.length_range] at t tot
    omega
  obtain ⟨i,hi,j,hj,eq,ne⟩ := dup
  have r := bd i hi
  have s := bd j hj
  have n : i/2≠j/2 := fun e => ne (different i j r e eq)
  obtain ⟨x,hx⟩ := pick i r
  obtain ⟨y,hy⟩ := pick j s
  have yy : f i ∈ W (j/2) := eq.symm ▸ y
  have xx : f j ∈ W (i/2) := eq ▸ x
  refine ⟨i/2,j/2,by omega,by omega,n,?_,?_,⟨f i,deckSparse a b _ _ n _ x yy⟩,?_⟩
  · intro d
    exact (keep i hi).2 (List.mem_map.mpr ⟨_,d,block i j r n yy⟩)
  · intro d
    exact (keep j hj).2 (List.mem_map.mpr ⟨_,d,block j i s (Ne.symm n) xx⟩)
  exact collision c (deckSparse a b _ _ n _ x yy) hx (eq.symm ▸ hy)

#print axioms fourPairs
end Threats.Correlation

