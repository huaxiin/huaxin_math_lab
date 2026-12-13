import OneBlack
import OctetSharp
import SharpEight
open Relay Relay.Mark
namespace Threats.Lone
open Correlation Rules Band
universe u
variable {X : Type u} {I : Board X → Prop} {bad : Board X → Prop}

def twoSolo (I : Board X → Prop) (g : List X) :=
  ∃ x y, x ∈ g ∧ y ∈ g ∧ x≠y ∧ solo I g x ∧ solo I g y

def jointBlack (I : Board X → Prop) (g : List X) :=
  ∃ a, Core I g a ∧ ∃ x y, x ∈ a ∧ y ∈ a ∧ x≠y

theorem jointOfFew (c : Closed bad I) {g : List X} (k : filled I g)
    (f : ¬ twoSolo I g) : jointBlack I g := by
  apply Classical.byContradiction
  intro n
  have one (x) (r : critical I g x) : solo I g x := by
    obtain ⟨a,t,u⟩ := r
    rintro ⟨p,h,w⟩
    apply t.miss
    refine ⟨p,h,fun i m => ⟨(w i m).1,fun q => (w i m).2 ?_⟩⟩
    exact Classical.byContradiction fun e => n ⟨a,t,i,x,q,u,e⟩
  obtain ⟨x,y,a,b,r,p,q⟩ := twoCritical c k
  exact f ⟨x,y,a,b,r,one x p,one y q⟩

theorem countSolo (c : Closed bad I) (W : Nat → List X) (ks : List Nat) (nd : ks.Nodup)
    (good : ∀ k ∈ ks, twoSolo I (W k))
    (sep : ∀ k ∈ ks, ∀ l ∈ ks, k≠l → sparsely W k l) :
    ∃ s : List X, s.Nodup ∧ s.length = 2*ks.length ∧
      ∀ i ∈ s, ∃ k ∈ ks, i ∈ W k ∧ solo I (W k) i := by
  apply allocation (fun k i => i ∈ W k ∧ solo I (W k) i) _ nd
  · intro k t
    obtain ⟨x,y,a,b,e,u,v⟩ := good k t
    exact ⟨x,y,e,⟨a,u⟩,b,v⟩
  rintro k j l t n i ⟨a,u⟩ ⟨b,v⟩
  exact clash c u v (sep k j l t n i a b).2.2

theorem missing (c : Closed bad I) (W : Nat → List X) (ks : List Nat) (nd : ks.Nodup)
    (good : ∀ k ∈ ks, filled I (W k))
    (sep : ∀ k ∈ ks, ∀ l ∈ ks, k≠l → sparsely W k l)
    (board : List X) (inside : ∀ k ∈ ks, ∀ i ∈ W k, i ∈ board)
    (skip : List Nat) (limit : board.length + 2*skip.length < 2*ks.length) :
    ∃ k ∈ ks, k ∉ skip ∧ ¬ twoSolo I (W k) ∧ jointBlack I (W k) := by
  obtain ⟨js,n,r,t⟩ := trim ks skip nd
  apply Classical.byContradiction
  intro h
  have ok (k) (u : k ∈ js) : twoSolo I (W k) :=
    Classical.byContradiction fun f =>
      h ⟨k,(r k u).1,(r k u).2,f,jointOfFew c (good k (r k u).1) f⟩
  obtain ⟨s,d,v,q⟩ := countSolo c W js n ok
    (fun k u l w => sep k (r k u).1 l (r l w).1)
  have sub : s ⊆ board := by
    intro i m
    obtain ⟨k,u,f,_⟩ := q i m
    exact inside k (r k u).1 i f
  have := d.length_le_of_subset sub
  omega

theorem pressure {bad : Board Square → Prop} {I : Board Square → Prop}
    (c : Closed bad I) (a b : Int) (g : defendedHere I a b)
    (skip : List Nat) (few : skip.length ≤ 1) :
    ∃ k, k<100 ∧ k ∉ skip ∧ ¬ twoSolo I (deck a b k) ∧ jointBlack I (deck a b k) := by
  obtain ⟨k,u,y⟩ := missing c (deck a b) (List.range 100) List.nodup_range
    (fun k h => g k (List.mem_range.mp h)) (fun k _ l _ => deckSparse a b k l)
    (rect a b) (fun k h => inRect a b k (List.mem_range.mp h))
    skip (by simp only [rect,List.length_map,List.length_range]; omega)
  exact ⟨k,List.mem_range.mp u,y⟩

theorem narrow {D : Pattern Square → Prop} (u : unary D)
    (c : Closed (loss band) (Avoid D)) : False := by
  have test : defendedHere (Avoid D) 0 0 := by
    intro k w p hp f
    apply c.safe p hp
    refine ⟨_,⟨deckSeven 0 0 k,?_⟩,f⟩
    intro i m
    exact (boundDeck 0 0 k w i m).2.2
  obtain ⟨_,_,_,_,a,k,x,y,r,t,n⟩ := pressure c 0 0 test [] (by decide)
  obtain ⟨z,h,_,w⟩ := exactRule k
  exact n (u z h _ _ ((w x).mpr r) ((w y).mpr t))

def binary (D : Pattern Square → Prop) :=
  ∀ t, D t → ∃ xs : List Square, xs.length ≤ 2 ∧ ∀ i, hit t i → i ∈ xs

def short (xs : List (Rule Square)) := xs.all fun r => decide (r.need.length ≤ 2)

theorem lifted {xs : List (Rule Square)} (v : short xs) (f : Square → Square)
    (t) (m : pool (xs.map (liftR f)) t) :
    ∃ ys : List Square, ys.length ≤ 2 ∧ ∀ i, hit t i → i ∈ ys := by
  obtain ⟨r,h,rfl⟩ := m
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp h
  refine ⟨a.need.map f,?_,fun i e => e.2⟩
  rw [List.length_map]
  exact of_decide_eq_true (List.all_eq_true.mp v a k)

def exactTwo (L : List Square → Prop) :=
  (∃ D, binary D ∧ real L (Avoid D) ∧ separates (Avoid D) twoAxes) ∧
  ¬ (∃ D, unary D ∧ Closed (loss L) (Avoid D))

set_option maxHeartbeats 3000000 in
theorem doubled :
    exactTwo band ∧ exactTwo Eight.strip ∧ exactTwo Octet.windows := by
  refine ⟨⟨⟨forbidden 5 charts,?_,realDefense,resolution⟩,
    fun ⟨_,u,c⟩ => narrow u c⟩,⟨⟨forbidden 6 Eight.plan,?_,Eight.genuine,Eight.resolution8⟩,?_⟩,
    ⟨⟨Octet.banned Octet.mosaic,?_,Octet.playEight,Octet.splits⟩,?_⟩⟩
  · rintro t ⟨k,h⟩
    exact lifted (xs:=book charts) (by decide +kernel) (move 5 k) t h
  · rintro t ⟨k,h⟩
    exact lifted (xs:=book Eight.plan) (by decide +kernel) (move 6 k) t h
  · rintro ⟨D,u,c⟩
    apply narrow u
    refine ⟨c.empty,?_,c.play⟩
    rintro p hp ⟨g,⟨k,r⟩,w⟩
    exact c.safe p hp ⟨_,⟨k,fun i hi => by have z := r i hi; omega⟩,w⟩
  · rintro t ⟨k,h⟩
    exact lifted (xs:=book Octet.mosaic) (by decide +kernel) (Octet.slide k) t h
  · rintro ⟨D,u,c⟩
    have a : Closed (loss Octet.strip8) (Avoid D) :=
      ⟨c.empty,fun p hp ⟨g,k,w⟩ => c.safe p hp ⟨g,k.1,w⟩,c.play⟩
    exact Octet.crowd a (noOverlap a linearAxes (fun _ _ _ _ _ => singleton u))

#print axioms missing
#print axioms pressure
#print axioms doubled
end Threats.Lone

