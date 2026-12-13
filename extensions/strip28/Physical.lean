import Seam
open Relay Relay.Mark
namespace StripBook.Higher

/-- For ends shorter than four rows discard any extra target that would
    extend beyond the end. For all other ends this is exactly endBlock. -/
def actualEnd (n : Nat) : Family :=
  (endBlock n).filter (fun g => g.all (fun i => decide (i < 4*n)))

theorem insideTile {n i : Nat} {g : List Nat} (mem : g ∈ tile n) (e : i ∈ g) : i < 4*n := by
  simp only [tile,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range] at mem
  rcases mem with ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩ <;>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e <;> have := List.mem_range.mp ha <;> omega

theorem sameEnd {n : Nat} (h : 4 ≤ n) : actualEnd n = endBlock n := by
  unfold actualEnd
  apply List.filter_eq_self.mpr
  intro g hg
  apply List.all_eq_true.mpr
  intro i hi
  apply decide_eq_true
  simp only [endBlock,List.mem_append] at hg
  rcases hg with (t|v)|d
  · exact insideTile t hi
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp v
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    have a := List.mem_range.mp hx
    have b := List.mem_range.mp hy
    omega
  · simp at d
    rcases d with rfl|rfl|rfl <;> simp at hi <;> omega

def extent (m n : Nat) (b : Bool) : Nat := if b then m else n

theorem insideSide (m n i : Nat) (hi : i < 4*(m+n)) :
    (sendTo m i).2 < 4*extent m n (sendTo m i).1 := by
  unfold sendTo extent
  split <;> simp <;> omega

theorem actualGlue {m n : Nat} (a : Wins (actualEnd m)) (b : Wins (actualEnd n)) :
    Wins (tile (m+n)) := by
  have blocks : Defends (spread (fun k => bad (actualEnd (extent m n k)))) := by
    apply simultaneous
    intro k
    cases k
    · exact b
    · exact a
  refine restrict (sendTo m) (distinct m) ?_ blocks
  intro p fail
  let q : Board (Bool × Nat) :=
    fun z => if z.2 < 4*extent m n z.1 then p z else white
  have h : bad (tile (m+n)) (q ∘ sendTo m) := by
    obtain ⟨g,hg,u⟩ := fail
    refine ⟨g,hg,?_⟩
    intro i hi
    simpa only [Function.comp_apply,q,ite_eq_left (insideSide m n i (insideTile hg hi))] using u i hi
  obtain ⟨k,e,he,t⟩ := cover (m := m) (n := n) q h
  have used (i : Nat) (hi : i ∈ e) : i < 4*extent m n k ∧ p (k,i)=black := by
    have r := t i hi
    change (if i < 4*extent m n k then p (k,i) else white) = black at r
    split at r
    · exact ⟨by assumption,r⟩
    · contradiction
  refine ⟨k,e,List.mem_filter.mpr ⟨?_,?_⟩,fun i hi => (used i hi).2⟩
  · cases k <;> exact he
  exact List.all_eq_true.mpr (fun i hi => decide_eq_true (used i hi).1)

theorem allHeights {m n h : Nat} (a : Wins (actualEnd m)) (b : Wins (actualEnd n))
    (le : h ≤ m+n) : RealDefense h := finish (down le (actualGlue a b))

#print axioms allHeights
end StripBook.Higher

