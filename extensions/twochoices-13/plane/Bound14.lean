import Price9
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat} {x y a b : X}
variable (r : Rule T)

theorem Block.cost14 (t : T.Block k x y a b) : 14 ≤ total T.V (fee r k) := by
  have m : T.thin k := ⟨_,_,_,_,t⟩
  have on : ∀ z∈[x,y,a,b], T.active k z := by
    simp [t.first.1.1,t.second.1.1,t.third.1,t.fourth.1]
  have h := few (b:=T.V) t.distinct (fun {z} v => T.inside (T.site (on z v))) (fee r k)
  simpa [fLoose r t.first,fLoose r t.second,fLow r t.third,fLow r t.fourth,m] using h

theorem TypeR.cost14 (t : T.TypeR k x y) : 14 ≤ total T.V (fee r k) := by
  have on : ∀ z∈[x,y], T.active k z := by simp [t.fst.1.1,t.snd.1.1]
  have h := few (b:=T.V) (show [x,y].Nodup by simp [t.ne])
    (fun {z} v => T.inside (T.site (on z v))) (fee r k)
  simpa [fHigh r t.fst,fHigh r t.snd] using h

theorem twice (k : Nat) (x : X) : 2*T.units k x ≤ fee r k x := by
  by_cases m : T.active k x
  case neg => simp [units,fee,m]
  rcases category m with h|h|h|h
  · rw [soloQ h,fSingle r h];decide
  · rw [mainQ h,fHigh r h];decide
  · rw [loanQ r h,fLow r h];decide
  rw [looseQ h,fLoose r h]
  split <;> decide

theorem cost14 (e : k∈T.E) : 14 ≤ total T.V (fee r k) := by
  by_cases low : T.q k ≤ 6
  · rcases (light r e low).2 with ⟨_,_,b⟩|⟨_,_,_,_,b⟩
    · exact b.cost14 r
    exact b.cost14 r
  have larger (s : List X) : 2*total s (T.units k) ≤ total s (fee r k) := by
    induction s with
    | nil => simp
    | cons z s ih =>
      rw [t1,t1]
      have := twice r k z
      omega
  unfold q at low
  have := larger T.V
  omega

include r in
theorem linearBound : 14*T.E.length ≤ 9*T.V.length := by
  have lower (s : List Nat) (c : s⊆T.E) :
      14*s.length ≤ total s (fun k => total T.V (fee r k)) := by
    induction s with
    | nil => simp
    | cons k s ih =>
      rw [t1,List.length_cons]
      have h := cost14 r (c (List.mem_cons_self (a:=k)))
      have f := ih (fun {_} u => c (List.mem_cons_of_mem _ u))
      omega
  have upper (s : List X) :
      total s (fun x => total T.E (fun k => fee r k x)) ≤ 9*s.length := by
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [t1,List.length_cons]
      have h := supply9 r x
      omega
  have h := lower T.E (fun {_} v => v)
  rw [exchange T.E T.V (fee r)] at h
  exact Nat.le_trans h (upper _)

#print axioms linearBound
end Flex.Board
