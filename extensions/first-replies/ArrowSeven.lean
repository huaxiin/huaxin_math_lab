import ArrowFork
import OctetRows
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation

theorem lengthSeven {g : List Square} (w : lines g) :
    g.length=7 ∧ g.Nodup := by
  rcases w with ⟨x,y,t,_,rfl⟩|⟨x,y,rfl⟩
  · refine ⟨by simp [pixels],Octet.quotaMap _ (List.range 7) List.nodup_range ?_⟩
    intro i _ j _ h
    simp only [Prod.mk.injEq] at h
    omega
  refine ⟨by simp [pixels],Octet.quotaMap _ (List.range 7) List.nodup_range ?_⟩
  intro i _ j _ h
  simp only [Prod.mk.injEq] at h
  omega

theorem overload (p : Table) (W : Nat → List Square) (D : Nat → Dir)
    (limit : Nat) (region : List Square)
    (within : ∀ k, k<limit → ∀ i ∈ W k, i ∈ region)
    (nonempty : ∀ k, k<limit → W k ≠ [])
    (uniqueLine : ∀ k, k<limit → ∀ l, l<limit → ∀ i ∈ W k, i ∈ W l → D k=D l → k=l)
    (skip : List Nat) (few : region.length+2*skip.length < 2*limit) :
    ∃ k, k<limit ∧ k ∉ skip ∧ ∃ z ∈ W k,
      ∀ x ∈ W k, x≠z → cross p (D k) x := by
  let K (k : Nat) (x : Square) := x ∈ W k ∧ p.arm x=D k
  obtain ⟨ks,n,r,t⟩ := trim (List.range limit) skip List.nodup_range
  apply Classical.byContradiction
  intro no
  have fit (k) (u : k ∈ ks) : k<limit := List.mem_range.mp (r k u).1
  have test (k) (u : k ∈ ks) : ∃ x y, x≠y ∧ K k x ∧ K k y := by
    apply Classical.byContradiction
    intro e
    apply no
    refine ⟨k,fit k u,(r k u).2,?_⟩
    by_cases h : ∃ x, K k x
    · obtain ⟨x,m⟩ := h
      exact ⟨x,m.1,fun y v j l => e ⟨x,y,Ne.symm j,m,v,l⟩⟩
    have pos := nonempty k (fit k u)
    obtain ⟨z,q⟩ := someMember pos
    exact ⟨z,q,fun y v _ f => h ⟨y,v,f⟩⟩
  have one (k) (u : k ∈ ks) (l) (m : l ∈ ks) (ne : k≠l) (i)
      (s : K k i) (v : K l i) : False :=
    ne (uniqueLine k (fit k u) l (fit l m) i s.1 v.1 (s.2.symm.trans v.2))
  obtain ⟨s,d,v,w⟩ := allocation K ks n test one
  have sub : s ⊆ region := by
    intro i m
    obtain ⟨k,u,j⟩ := w i m
    exact within k (fit k u) i j.1
  have total := d.length_le_of_subset sub
  simp only [List.length_range] at t
  omega

theorem exposed (p : Table) (a b : Int) (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k, k<100 ∧ k ∉ skip ∧ ∃ z ∈ deck a b k,
      ∀ x ∈ deck a b k, x≠z → cross p (direction k) x := by
  apply overload p _ _ 100 (rect a b) (inRect a b) _ (fun k _ l _ => uniqueIndex a b k l) skip
  · simp only [rect,List.length_range,List.length_map]
    omega
  intro k _ ne
  have s := (lengthSeven (deckSeven a b k)).1
  simp [ne] at s

/-- Every proposed eight-neighbour table has two different vulnerable
    goals in every translate. A player may exclude one goal in advance.
    With distinct tips in the rectangle the whole response line is
    previously empty. Without distinctness it is free of white. -/
theorem forceSix (p : Table) (a b : Int) (pure : Bool)
    (inj : pure=true → injectiveOn p (rect a b))
    (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k, k<100 ∧ k ∉ skip ∧ lines (deck a b k) ∧
      Press p pure (deck a b k) (direction k) 6 (fun _ => free) := by
  obtain ⟨k,u,q,z,m,e⟩ := exposed p a b skip few
  have g := deckSeven a b k
  obtain ⟨w,n⟩ := lengthSeven g
  refine ⟨k,u,q,g,attackLine p pure (direction k) _ z m 6 (by decide) w n (fun x i y j => same a b k x y i j) e ?_⟩
  intro h x l y r
  exact inj h x (inRect a b k u _ l) y (inRect a b k u _ r)

#print axioms exposed
#print axioms forceSix
end Threats.Arrow

