import Rules

namespace Outside
abbrev Pairs := List (Nat × Nat)

theorem divideAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b) ▸ h

def sameOrFar (p q : Nat × Nat) : Bool :=
  p == q || (p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2)

def legal (P : Pairs) : Bool :=
  P.all fun p => p.1 != p.2 && P.all (sameOrFar p)

def within (e : Nat) (p : Nat × Nat) := e.testBit p.1 && e.testBit p.2

def paired (F : Goals) (P : Pairs) : Bool :=
  legal P && F.all fun e => P.any (within e)

theorem mate {P : Pairs} (ok : legal P = true) (b : Nat) :
    ∃ w, b ≠ w ∧ ∀ p ∈ P, b = p.1 ∨ b = p.2 → w = p.1 ∨ w = p.2 := by
  by_cases h : ∃ p ∈ P, b = p.1 ∨ b = p.2
  · obtain ⟨p,hp,h⟩ := h
    have good := divideAnd (List.all_eq_true.mp ok p hp)
    have n : p.1 ≠ p.2 := by simpa using good.1
    have agree : ∀ q ∈ P, b = q.1 ∨ b = q.2 → p = q := by
      intro q hq g
      have t := List.all_eq_true.mp good.2 q hq
      simp only [sameOrFar, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at t
      rcases t with same | ⟨⟨⟨a,c⟩,d⟩,e⟩
      · exact same
      · rcases h with rfl | rfl <;> rcases g with g|g <;> contradiction
    rcases h with rfl | rfl
    · exact ⟨p.2,n,fun q m z => Or.inr (congrArg Prod.snd (agree q m z))⟩
    · exact ⟨p.1,n.symm,fun q m z => Or.inl (congrArg Prod.fst (agree q m z))⟩
  · exact ⟨b+1,by omega,fun p hp t => False.elim (h ⟨p,hp,t⟩)⟩

theorem byPairs {F : Goals} {P : Pairs} (h : paired F P = true) : Safe F := by
  obtain ⟨ok,hh⟩ := divideAnd h
  let I := fun G : Goals => ∀ e ∈ G, ∃ p ∈ P, e.testBit p.1 = true ∧ e.testBit p.2 = true
  refine ⟨I,?_,?_⟩
  · constructor
    · intro G a v
      obtain ⟨p,_,t,_⟩ := a 0 v
      simp at t
    · intro G a b
      obtain ⟨w,z,t⟩ := mate ok b
      refine ⟨w,z,?_⟩
      intro e he
      obtain ⟨u,hu,hw,rfl⟩ := mem_turn.mp he
      obtain ⟨p,hp,l,r⟩ := a u hu
      have g : ¬(b = p.1 ∨ b = p.2) := by
        intro k
        rcases t p hp k with rfl | rfl
        · exact Bool.noConfusion (l.symm.trans hw)
        · exact Bool.noConfusion (r.symm.trans hw)
      exact ⟨p,hp,(mem_dec _ _ _).mpr ⟨l,fun k => g (Or.inl k)⟩,
        (mem_dec _ _ _).mpr ⟨r,fun k => g (Or.inr k)⟩⟩
  · intro e v
    obtain ⟨p,o,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp hh e v)
    exact ⟨p,o,divideAnd both⟩

/-- A branch can terminate in a fixed pairing or cite a previously checked game. -/
inductive Leaf where
  | pairs (p : Pairs)
  | ref (number : Nat)
abbrev Entry := Nat × Nat × Leaf

def permit (L : List Goals) (F : Goals) : Leaf → Bool
 | .pairs p => paired F p
 | .ref i => match L[i]? with
    | some G => checkCover F G
    | none => false

def known (L : List Goals) : Prop := ∀ G ∈ L, Safe G
theorem permit_ok {L : List Goals} {F : Goals} {v : Leaf} (p : known L)
    (h : permit L F v = true) : Safe F := by
  cases v with
  | pairs a => exact byPairs h
  | ref i =>
    simp only [permit] at h
    split at h
    next G hm =>
      exact (p G (List.mem_of_getElem? hm)).weaken (covers h)
    next => contradiction

def near (F : Goals) (b : Nat) := F.any fun e => e.testBit b

def prove (L : List Goals) (F : Goals) (n : Nat) (T : List Entry) : Bool :=
  (F.all fun e => e != 0 && decide (e < 2^n)) &&
  (List.range n).all fun b => !near F b ||
    T.any fun r => r.1 == b && b != r.2.1 && permit L (turn F b r.2.1) r.2.2

theorem proved {L : List Goals} {F : Goals} {n : Nat} {T : List Entry}
    (p : known L) (h : prove L F n T = true) : Safe F := by
  obtain ⟨a,d⟩ := divideAnd h
  have s := fun e v => divideAnd (List.all_eq_true.mp a e v)
  apply play
  · intro v
    have r := (s 0 v).1
    simp at r
  · intro b hb
    have g : b < n := small (fun e v => of_decide_eq_true (s e v).2) hb
    have x := List.all_eq_true.mp d b (List.mem_range.mpr g)
    have y : near F b = true := List.any_eq_true.mpr hb
    simp only [y, Bool.not_true, Bool.false_or] at x
    obtain ⟨r,_,ok⟩ := List.any_eq_true.mp x
    obtain ⟨z,t⟩ := divideAnd ok
    exact ⟨r.2.1,bne_iff_ne.mp (divideAnd z).2,permit_ok p t⟩

theorem emptyKnown : known [] := by simp [known]
theorem knows {L : List Goals} {F : Goals} (h : Safe F) (d : known L) : known (F::L) := by
  intro G m
  rcases List.mem_cons.mp m with rfl | r
  · exact h
  · exact d G r
end Outside

