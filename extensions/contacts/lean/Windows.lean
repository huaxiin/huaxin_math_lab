module
public import Bounds
public import Transfer
meta import Bounds
meta import Transfer
@[expose] public section
/-! # Arbitrary subsets of the 32 assigned windows

Each of eight groups has four starts. The lower group for column x has
starts 0,-1,-2,-3 and the upper group has 1,2,3,4. For a cross-boundary
window the promise applies to the intersection with this eight-row board.
All four-bit masks are allowed, including non-consecutive choices. -/
namespace Contacts
def choices (m : Nat) := (List.range 4).filter fun i => m.testBit i
def pop (m : Nat) := (choices m).length
def window (x : Nat) (y : Int) : Nat :=
  cardMask (((List.range 8).filter fun (r : Nat) => decide (y ≤ Int.ofNat r ∧ Int.ofNat r < y+7)).map
    (fun r => x + 4*r))
def group (m i : Nat) : Game :=
  (choices m).map fun (j : Nat) => window (i%4) (if i<4 then -(Int.ofNat j) else Int.ofNat j+1)
def shortest (t i : Nat) : Game :=
  if t=0 then [] else [vertical (i%4) (if i<4 then 0 else t) (8-t)]
def segmentList (l : Row) := l.zipIdx.flatMap (fun z => group z.1 z.2)
def validList (l : Row) := l.length=8 ∧ ∀ t ∈ l, t < 16
def promised (l : Row) := core ++ segmentList l
def tally (l : Row) := score (l.map pop)
def filled (t : Nat) := 2^t-1

theorem one_group : ∀ i : Fin 8, ∀ m : Fin 16,
    pop m ≤ 4 ∧ fits (group m i) (shortest (pop m) i) = true := by native_decide

theorem filled_group : ∀ i : Fin 8, ∀ t : Fin 5, filled t < 16 ∧ pop (filled t) = t.val ∧
    fits (shortest t i) (group (filled t) i) = true := by native_decide

theorem flat_refines {l : Row} {p q : Nat → Nat → Game}
    (len : l.length=8) (h : ∀ m ∈ l, ∀ i : Fin 8, Refines (p m i) (q m i)) :
    Refines (l.zipIdx.flatMap (fun z => p z.1 z.2)) (l.zipIdx.flatMap (fun z => q z.1 z.2)) := by
  intro e he
  obtain ⟨⟨m,i⟩,mem,t⟩ := List.mem_flatMap.mp he
  have lem := List.mem_zipIdx mem
  have hi := lem.2.1
  have hm : m ∈ l := lem.2.2.symm ▸ List.getElem_mem _
  obtain ⟨x,hx,v⟩ := h _ hm ⟨i,by omega⟩ e t
  exact ⟨x,List.mem_flatMap.mpr ⟨(m,i),mem,hx⟩,v⟩

theorem compress {l} (v : validList l) :
    Profile (l.map pop) ∧ Refines (promised l) (named (l.map pop)) := by
  constructor
  · refine ⟨by simp [v.1],?_⟩
    intro t h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    exact (one_group 0 ⟨m,v.2 _ hm⟩).1
  · refine join_refines (refine_refl _) ?_
    rw [bands,List.zipIdx_map,List.flatMap_map]
    apply flat_refines (p:=group) (q:=fun m i => shortest (pop m) i) v.1
    exact fun m hm i => fits_iff.mp (one_group i ⟨m,v.2 _ hm⟩).2

theorem expand_list {a} (p : Profile a) :
    validList (a.map filled) ∧ tally (a.map filled) = score a ∧
    Refines (named a) (promised (a.map filled)) := by
  constructor
  · refine ⟨by simp [p.1],?_⟩
    intro t h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    exact (filled_group 0 ⟨m,Nat.lt_succ_of_le (p.2 _ hm)⟩).1
  constructor
  · unfold tally
    rw [List.map_map]
    have h : a.map (pop ∘ filled) = a.map id := by
      apply List.map_congr_left
      exact fun t ht => (filled_group 0 ⟨t,Nat.lt_succ_of_le (p.2 _ ht)⟩).2.1
    rw [h,List.map_id]
  · refine join_refines (refine_refl _) ?_
    rw [segmentList,List.zipIdx_map,List.flatMap_map]
    apply flat_refines (p:=shortest) (q:=fun m i => group (filled m) i) p.1
    exact fun m hm i => fits_iff.mp (filled_group i ⟨m,Nat.lt_succ_of_le (p.2 _ hm)⟩).2.2

def Before (k : Nat) := ∃ l, validList l ∧ k ≤ tally l ∧ Safe (promised l)
def After (k : Nat) := ∀ b : Fin 32, ∃ l, validList l ∧ k ≤ tally l ∧ Answer (promised l) b

theorem before_iff (ok : libraryOK) (k : Nat) : Before k ↔ k ≤ 11 := by
  constructor
  · rintro ⟨l,v,h,s⟩
    have p := compress v
    exact Nat.le_trans h (pre_limit p.1 (safe_mono p.2 s))
  · intro h
    have p := (row_valid (k:=11) (by decide +kernel : checkRow fixedRow 11)).1
    obtain ⟨v,f,r⟩ := expand_list p
    refine ⟨_,v,?_,safe_mono r (fixed_safe ok)⟩
    rw [f]; exact h

theorem after_iff (ok : libraryOK) (k : Nat) : After k ↔ k ≤ 17 := by
  constructor
  · intro t
    obtain ⟨l,v,h,w,_,s⟩ := t ⟨4,by decide⟩
    obtain ⟨p,r⟩ := compress v
    exact Nat.le_trans h (adaptive_limit p (safe_mono (refW (refB r 4) w) s))
  · intro h b
    have test := (table_row b).1.1
    unfold ordinaryTest at test
    generalize expandRow table17 b.val = z at test
    obtain ⟨w,a⟩ := z
    simp only [Bool.and_eq_true,bne_iff_ne] at test
    obtain ⟨p,hp⟩ := row_valid test.1.1.1
    obtain ⟨v,u,r⟩ := expand_list p
    refine ⟨_,v,by rw [u]; exact Nat.le_trans h hp,w,test.1.2,?_⟩
    have q : Refines (named a ++ pairs ins) (named a) :=
      fun e he => ⟨_,List.mem_append_left _ he,sub_refl _⟩
    exact safe_mono (refW (refB (refine_trans q r) _) _) (use_library ok test.2)

end Contacts
