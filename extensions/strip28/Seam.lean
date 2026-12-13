import Heights
open Relay Relay.Mark
namespace StripBook.Higher

/- Row 0 of either end is next to the common seam. The labels outside
   the actual brick are retained so that restrict works on all Nat. -/
def sendTo (m i : Nat) : Bool × Nat :=
  if i < 4*m then (true, i%4 + 4*(m-1-i/4)) else (false, i-4*m)

theorem distinct (m i j : Nat) (e : sendTo m i = sendTo m j) : i = j := by
  unfold sendTo at e
  split at e <;> split at e <;> simp at e <;> omega

def targets (m n : Nat) (b : Bool) : Family := if b then endBlock m else endBlock n

set_option maxHeartbeats 1400000
theorem cover {m n : Nat} (p : Board (Bool × Nat)) (hit : bad (tile (m+n)) (p ∘ sendTo m)) :
    spread (fun b => bad (targets m n b)) p := by
  let atGrid (x y : Nat) := p (sendTo m (x+4*y)) = black
  have near {x y : Nat} (hx : x < 4) (hy : y < m) (u : atGrid x y) :
      p (true,x+4*(m-1-y)) = black := by
    have eq : sendTo m (x+4*y) = (true,x+4*(m-1-y)) := by
      unfold sendTo
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    exact eq ▸ u
  have far {x y : Nat} (hy : m ≤ y) (u : atGrid x y) :
      p (false,x+4*(y-m)) = black := by
    have eq : sendTo m (x+4*y) = (false,x+4*(y-m)) := by
      unfold sendTo
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    exact eq ▸ u
  have four (b : Bool) (f : Nat → Nat)
      (mem : (List.range 4).map (fun x => x+4*f x) ∈ tile (if b then m else n))
      (all : ∀ x, x < 4 → p (b,x+4*f x) = black) :
      spread (fun c => bad (targets m n c)) p := by
    refine ⟨b,(List.range 4).map (fun x => x+4*f x),?_,?_⟩
    · cases b <;> exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem)))
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact all x (List.mem_range.mp hx)
  have small (b : Bool) (g : List Nat) (mem : g ∈ [[1,4],[2,5,8],[1,6,11]])
      (all : ∀ i ∈ g, p (b,i) = black) :
      spread (fun c => bad (targets m n c)) p := by
    refine ⟨b,g,?_,all⟩
    cases b <;> exact List.mem_append.mpr (.inr mem)
  rcases hit with ⟨g,hg,h⟩
  simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at hg
  rcases hg with ((⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩) | ⟨x,hx,y,hy,rfl⟩
  · have run (x : Nat) (hx : x < 4) : atGrid x y :=
      h _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
    by_cases l : y < m
    · refine four true (fun _ => m-1-y) ?_ ?_
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inl (List.mem_map.mpr ⟨m-1-y,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩))))))
      exact fun x hx => near hx l (run x hx)
    · refine four false (fun _ => y-m) ?_ ?_
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inl (List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩))))))
      exact fun x hx => far (by omega) (run x hx)
  · have run (x : Nat) (hx : x < 4) : atGrid x (y+x) :=
      h _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
    by_cases l : y+3 < m
    · refine four true (fun x => m-4-y+3-x) ?_ ?_
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨m-4-y,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩))))
      intro x hx
      rw [show m-4-y+3-x=m-1-(y+x) by omega]
      exact near hx (by omega) (run x hx)
    by_cases r : m ≤ y
    · refine four false (fun x => y-m+x) ?_ ?_
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩))))))
      intro x hx
      rw [show y-m+x=y+x-m by omega]
      exact far (by omega) (run x hx)
    have e : m=y+1 ∨ m=y+2 ∨ m=y+3 := by omega
    rcases e with e|e|e
    · apply small false [1,6,11] (by decide)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · simpa [e] using far (by omega) (run 1 (by decide))
      · simpa [e] using far (by omega) (run 2 (by decide))
      · simpa [e] using far (by omega) (run 3 (by decide))
    · apply small true [1,4] (by decide)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · simpa [e] using near (by decide) (by omega) (run 1 (by decide))
      · simpa [e] using near (by decide) (by omega) (run 0 (by decide))
    · apply small true [2,5,8] (by decide)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · simpa [e] using near (by decide) (by omega) (run 2 (by decide))
      · simpa [e] using near (by decide) (by omega) (run 1 (by decide))
      · simpa [e] using near (by decide) (by omega) (run 0 (by decide))
  · have run (x : Nat) (hx : x < 4) : atGrid x (y+3-x) :=
      h _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
    by_cases l : y+3 < m
    · refine four true (fun x => m-4-y+x) ?_ ?_
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨m-4-y,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩))))))
      intro x hx
      rw [show m-4-y+x=m-1-(y+3-x) by omega]
      exact near hx (by omega) (run x hx)
    by_cases r : m ≤ y
    · refine four false (fun x => y-m+3-x) ?_ ?_
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩))))
      intro x hx
      rw [show y-m+3-x=y+3-x-m by omega]
      exact far (by omega) (run x hx)
    have e : m=y+1 ∨ m=y+2 ∨ m=y+3 := by omega
    rcases e with e|e|e
    · apply small false [2,5,8] (by decide)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · simpa [e] using far (by omega) (run 2 (by decide))
      · simpa [e] using far (by omega) (run 1 (by decide))
      · simpa [e] using far (by omega) (run 0 (by decide))
    · apply small false [1,4] (by decide)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · simpa [e] using far (by omega) (run 1 (by decide))
      · simpa [e] using far (by omega) (run 0 (by decide))
    · apply small true [1,6,11] (by decide)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · simpa [e] using near (by decide) (by omega) (run 1 (by decide))
      · simpa [e] using near (by decide) (by omega) (run 2 (by decide))
      · simpa [e] using near (by decide) (by omega) (run 3 (by decide))
  · have run (i : Nat) (hi : i < 7) : atGrid x (y+i) :=
      h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    have column (b : Bool) (e : List Nat)
        (mem : e ∈ endBlock (if b then m else n))
        (v : ∀ i ∈ e, p (b,i) = black) :
        spread (fun c => bad (targets m n c)) p := by
      refine ⟨b,e,?_,v⟩
      cases b <;> exact mem
    by_cases l : y+6 < m
    · apply column true ((List.range 7).map (fun i => x+4*(m-7-y+i)))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr
            ⟨m-7-y,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩⟩))))))
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have u := List.mem_range.mp hi
      rw [show m-7-y+i=m-1-(y+(6-i)) by omega]
      exact near hx (by omega) (run (6-i) (by omega))
    by_cases r : m ≤ y
    · apply column false ((List.range 7).map (fun i => x+4*(y-m+i)))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr
            ⟨y-m,List.mem_range.mpr (by first | omega | simp <;> omega),rfl⟩⟩))))))
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      rw [show y-m+i=y+i-m by omega]
      exact far (by omega) (run i (List.mem_range.mp hi))
    by_cases e : y+3 < m
    · apply column true ((List.range 4).map (fun i => x+4*i))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩))))
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have u := List.mem_range.mp hi
      have a := near hx (by omega) (run (m-1-y-i) (by omega))
      rwa [show m-1-(y+(m-1-y-i))=i by omega] at a
    · apply column false ((List.range 4).map (fun i => x+4*i))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩))))
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have u := List.mem_range.mp hi
      have a := far (by omega) (run (m-y+i) (by omega))
      rwa [show y+(m-y+i)-m=i by omega] at a

theorem glue {m n : Nat} (a : Wins (endBlock m)) (b : Wins (endBlock n)) :
    Wins (tile (m+n)) := by
  refine restrict (sendTo m) (distinct m) (cover (m := m) (n := n)) ?_
  apply simultaneous
  intro i
  cases i
  · exact b
  · exact a

theorem bounded {m n h : Nat} (a : Wins (endBlock m)) (b : Wins (endBlock n))
    (le : h ≤ m+n) : RealDefense h :=
  finish (down le (glue a b))

#print axioms bounded
end StripBook.Higher

