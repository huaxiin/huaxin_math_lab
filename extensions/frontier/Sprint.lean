import Concrete

namespace Outside

/-- Each surviving White goal has at least two as-yet unoccupied points.
    Test by removing the top bit. -/
def sound (G : Goals) : Bool := G.all fun e => dec e e.log2 != 0

theorem soundStep {G : Goals} (q : sound G = true) (w : Nat) : 0 ∉ playBlack G w := by
  intro u
  obtain ⟨e,h,t⟩ := List.mem_map.mp u
  have v := bne_iff_ne.mp (List.all_eq_true.mp q e h)
  apply v
  cases y : e.testBit w with
  | false =>
    have eq : e = 0 := by
      rw [←t]
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases g : w=i
      · subst i; simp [dec,y]
      · simp [dec,g]
    simp [eq,dec]
  | true =>
    have eq : e = 2^w := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases g : w=i
      · subst i; simp [y]
      · have a := congrArg (fun j => Nat.testBit j i) t
        simp [dec,g] at a
        simp [a,g]
    simp [eq,dec,Nat.log2_two_pow]

theorem soundRemain {G : Goals} {b : Nat} (q : sound (playWhite G b) = true) :
    0 ∉ G := by
  intro h
  apply soundStep q 0
  exact List.mem_map.mpr ⟨0,List.mem_filter.mpr ⟨h,by simp⟩,by simp [dec]⟩

theorem beforeRace {F G : Goals} (h : Race F G) : 0 ∉ G := by
  cases h with
  | final _ ok => exact ok
  | force _ ok _ => exact ok

theorem use_demand {F : Goals} {b x : Nat} (h : demand F b x = true) :
    On F b := by
  obtain ⟨e,s,q⟩ := List.any_eq_true.mp (divideAnd h).2
  exact ⟨_,s,by rw [beq_iff_eq.mp q]; simp⟩

theorem leave {F : Goals} {b x w : Nat} (h : demand F b x = true)
    (nw : b ≠ w) (n : w ≠ x) : 2^x ∈ turn F b w := by
  obtain ⟨a,v⟩ := divideAnd h
  have ne := bne_iff_ne.mp a
  obtain ⟨e,s,z⟩ := List.any_eq_true.mp v
  have g := beq_iff_eq.mp z
  subst e
  apply mem_turn.mpr
  refine ⟨_,s,by simp [nw,n.symm],?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases t : b = i
  · subst i; simp [dec,ne.symm]
  · simp [dec,t]

def preempt (G : Goals) : List (Nat × Nat) → Nat → Bool
  | [], x => sound (playWhite G x)
  | (u,v)::xs, x => sound (playWhite G u) && preempt (turn G v u) xs x

theorem preemptWins {F G : Goals} {xs : List (Nat × Nat)} {x y z : Nat}
    (a : wave F xs x y z = true) (q : preempt G xs x = true) : Race F G := by
  induction xs generalizing F G with
  | nil =>
    simp only [wave] at a
    simp only [preempt] at q
    obtain ⟨v,r⟩ := divideAnd a
    obtain ⟨d,u⟩ := divideAnd v
    refine .force (use_demand u) (soundRemain q) ?_
    intro w n
    by_cases k : w = y
    · subst w
      exact .final (leave r n (bne_iff_ne.mp d)) (soundStep q y)
    · exact .final (leave u n k) (soundStep q w)
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    simp only [wave] at a
    simp only [preempt] at q
    obtain ⟨ta,ra⟩ := divideAnd a
    obtain ⟨tq,rq⟩ := divideAnd q
    refine .force (use_demand ta) (soundRemain tq) ?_
    intro w n
    by_cases t : w = v
    · subst w
      exact ih ra rq
    · exact .final (leave ta n t) (soundStep tq w)

def blast (F G : Goals) (ls : List Line) :=
  ls.any fun l => wave F l.1 l.2.1 l.2.2.1 l.2.2.2 && preempt G l.1 l.2.1

theorem blastWins {F G : Goals} {ls : List Line} (h : blast F G ls = true) :
    Race F G := by
  obtain ⟨_,_,q⟩ := List.any_eq_true.mp h
  exact preemptWins (divideAnd q).1 (divideAnd q).2

def raceCheck (F G : Goals) (b n : Nat) (keep : List Nat) (ls : List Line) : Bool :=
  near F b && !(G.contains 0) && (F.all fun e => decide (e < 2^n)) &&
  (G.all fun e => decide (e < 2^n)) && (keep.all fun w => decide (w < n)) &&
  decide (b < n) &&
  (List.range (n+1)).all fun w => b == w || keep.contains w ||
    blast (turn F b w) (turn G w b) ls

theorem highTurn {G : Goals} {b w n : Nat} (h : ∀ e ∈ G, e < 2^n)
    (a : n ≤ w) : turn G w b = turn G n b := by
  apply List.map_congr_left
  intro e he
  have t := h e (List.mem_filter.mp he).1
  have tw : e.testBit w = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) a))
  have tn := Nat.testBit_lt_two_pow t
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : w = i
  · subst i; simp [dec,tw]
  by_cases x : n = i
  · subst i; simp [dec,tn]
  simp [dec,z,x]

theorem raceWin {F G : Goals} {b n : Nat} {keep : List Nat} {ls : List Line}
    (p : raceCheck F G b n keep ls = true)
    (extra : ∀ w ∈ keep, Race (turn F b w) (turn G w b)) : Race F G := by
  obtain ⟨s,work⟩ := divideAnd p
  obtain ⟨s,bn⟩ := divideAnd s
  obtain ⟨s,bound⟩ := divideAnd s
  obtain ⟨s,sg⟩ := divideAnd s
  obtain ⟨s,sf⟩ := divideAnd s
  obtain ⟨u,ok⟩ := divideAnd s
  have nb : b < n := of_decide_eq_true bn
  refine .force (b:=b) (List.any_eq_true.mp u) (by simpa using ok) ?_
  intro w ne
  have r := List.all_eq_true.mp work (min w n) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq,List.contains_iff_mem] at r
  rcases r with (g | g) | g
  · omega
  · have t : min w n < n := of_decide_eq_true (List.all_eq_true.mp bound _ g)
    rw [Nat.min_eq_left (by omega : w ≤ n)] at g
    exact extra w g
  · by_cases t : w ≤ n
    · rw [Nat.min_eq_left t] at g
      exact blastWins g
    · have z : n ≤ w := by omega
      rw [turn_eq (fun e v => of_decide_eq_true (List.all_eq_true.mp sf e v)) z,
          highTurn (fun e v => of_decide_eq_true (List.all_eq_true.mp sg e v)) z]
      rw [Nat.min_eq_right z] at g
      exact blastWins g

end Outside

