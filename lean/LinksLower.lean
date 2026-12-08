import UpperDefs

namespace SevenHall
open SevenUpper

abbrev Pt (h : Nat) := Fin (4*h)
abbrev Inside {h : Nat} (e : Nat) (p : Pt h) := e &&& cellBit p ≠ 0
abbrev Separate (h : Nat) (e g : Nat) :=
  ∀ p q : Pt h, p ≠ q → Inside e p → Inside e q → Inside g p → Inside g q → False

/-- Disjoint pairs form an involution with fixed points representing unused
cells. The two members chosen for a live goal must be distinct. This allows
partial covers, with no parity or completion assumption. -/
def PartialCover (h m b : Nat) : Prop :=
  ∃ f : Pt h → Pt h,
    (∀ p : Pt h, free m b p = true → free m b (f p) = true ∧ f (f p) = p) ∧
    ∀ e ∈ goals h, b &&& e = 0 → ∃ p : Pt h,
      free m b p = true ∧ f p ≠ p ∧ Inside e p ∧ Inside e (f p)

theorem pairCover_partial {h m b : Nat} (c : PairCover h m b) : PartialCover h m b := by
  obtain ⟨f,P,E⟩ := c
  refine ⟨f, fun p hp => ⟨(P p hp).1,(P p hp).2.2⟩, ?_⟩
  intro e he live
  obtain ⟨p,hp,ep,eq⟩ := E e he live
  exact ⟨p,hp,(P p hp).2.1,ep,eq⟩

/-- A pair covering two targets would put two distinct cells in their intersection. -/
theorem hallBound {h m b : Nat} (C : PartialCover h m b) (es : List Nat) (rooms : List (Pt h))
    (disj : es.Pairwise (Separate h))
    (live : ∀ e ∈ es, e ∈ goals h ∧ b &&& e = 0)
    (cap : ∀ e ∈ es, ∀ p : Pt h, free m b p = true → Inside e p → p ∈ rooms) :
    2*es.length ≤ rooms.length := by
  obtain ⟨f,hf,hit⟩ := C
  have build (ds : List Nat) (d : ds.Pairwise (Separate h))
      (l : ∀ e ∈ ds, e ∈ goals h ∧ b &&& e = 0) :
      ∃ a : List (Pt h), a.Nodup ∧ a.length = 2*ds.length ∧
        ∀ x ∈ a, free m b x = true ∧ ∃ g ∈ ds, Inside g x ∧ Inside g (f x) := by
    induction ds with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons e ds ih =>
      obtain ⟨sep,tailDis⟩ := List.pairwise_cons.mp d
      obtain ⟨a,an,al,aa⟩ := ih tailDis (fun g hg => l g (List.mem_cons_of_mem _ hg))
      obtain ⟨eg,eb⟩ := l e (List.mem_cons_self ..)
      obtain ⟨p,fp,ne,ep,eq⟩ := hit e eg eb
      obtain ⟨fq,rev⟩ := hf p fp
      have exclude (x : Pt h) (neq : x ≠ f x)
          (ex : Inside e x) (ex' : Inside e (f x)) : x ∉ a := by
        intro hx
        obtain ⟨_,g,gt,gx,gx'⟩ := aa x hx
        exact sep g gt x (f x) neq ex ex' gx gx'
      have pp := exclude p (Ne.symm ne) ep eq
      have qq := exclude (f p) (by rwa [rev]) eq (by rwa [rev])
      refine ⟨p :: f p :: a, by simp [List.nodup_cons,Ne.symm ne,pp,qq,an], ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨fp,e,List.mem_cons_self ..,ep,eq⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨fq,e,List.mem_cons_self ..,eq,by rwa [rev]⟩
        obtain ⟨fx,g,hg,gx,gx'⟩ := aa x hx
        exact ⟨fx,g,List.mem_cons_of_mem _ hg,gx,gx'⟩
  obtain ⟨a,nd,size,aa⟩ := build es disj live
  rw [← size]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨fx,g,hg,gx,_⟩ := aa x hx
  exact cap g hg x fx gx

def classes (h : Nat) : List (List Nat) :=
  let g := goals h
  let k := h+2*(h-3)
  (g.take k).map ([·]) ++ (List.range 4).map fun x =>
    ((g.drop k).drop (x*(h-6))).take (h-6)

def reps (h b : Nat) : List Nat :=
  (classes h).filterMap (fun ds => ds.find? fun e => b &&& e == 0)

def freeList (h m b : Nat) : List (Pt h) :=
  (List.finRange (4*h)).filter (fun p => free m b p)

def capacity (h m b : Nat) : Bool :=
  let vacant := freeList h m b
  decide (2*(reps h b).length ≤ vacant.length) &&
  (goals h).all fun e => b &&& e != 0 ||
    decide (2 ≤ (vacant.filter fun p : Pt h => e &&& cellBit p != 0).length)

def Static (h : Nat) : Prop :=
  (∀ ds ∈ classes h, ∀ e ∈ ds, e ∈ goals h) ∧
  (classes h).Pairwise (fun l r => ∀ e ∈ l, ∀ g ∈ r, Separate h e g)

theorem partialCover_capacity {h m b : Nat} (st : Static h) (c : PartialCover h m b) :
    capacity h m b = true := by
  obtain ⟨inGoals,ind⟩ := st
  have repDis : (reps h b).Pairwise (Separate h) := by
    apply List.pairwise_filterMap.mpr
    apply ind.imp
    intro a d distinct e he g hg
    exact distinct e (List.mem_of_find?_eq_some he) g (List.mem_of_find?_eq_some hg)
  have repLive : ∀ e ∈ reps h b, e ∈ goals h ∧ b &&& e = 0 := by
    intro e he
    obtain ⟨ds,dsMem,hfound⟩ := List.mem_filterMap.mp he
    exact ⟨inGoals ds dsMem e (List.mem_of_find?_eq_some hfound),
      eq_of_beq (List.find?_some (p := fun v => b &&& v == 0) hfound)⟩
  have mem (p : Pt h) (hp : free m b p = true) : p ∈ freeList h m b := by
    simp [freeList,hp]
  have large := hallBound c (reps h b) (freeList h m b) repDis repLive
    (fun _ _ p hp _ => mem p hp)
  simp only [capacity, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨large, ?_⟩
  intro e he
  by_cases live : b &&& e = 0
  · have htwo := hallBound c [e] ((freeList h m b).filter fun p : Pt h => e &&& cellBit p != 0)
        (by simp) (by simpa using And.intro he live) (by
          intro g hg p hp hit
          obtain rfl : g = e := by simpa using hg
          simp [mem p hp,hit])
    simpa [live] using htwo
  · simp [live]

theorem pairCover_capacity {h m b : Nat} (st : Static h) (c : PairCover h m b) :
    capacity h m b = true := partialCover_capacity st (pairCover_partial c)

instance (h e g : Nat) : Decidable (Separate h e g) := by
  unfold Separate Inside; infer_instance

instance (h : Nat) : Decidable (Static h) := by
  unfold Static; infer_instance

-- Static inequalities are checked only once for each board.
theorem static7 : Static 7 := by native_decide
theorem static8 : Static 8 := by native_decide
theorem static9 : Static 9 := by native_decide
theorem static10 : Static 10 := by native_decide
theorem static11 : Static 11 := by native_decide
end SevenHall

