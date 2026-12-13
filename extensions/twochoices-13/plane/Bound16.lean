import Price10
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat} {x y a b : X}
variable (r : Rule T)

theorem Block.cost16 (t : T.Block k x y a b) : 16 ≤ total T.V (bill8 r k) := by
  have m : T.thin k := ⟨_,_,_,_,t⟩
  have on : ∀ z∈[x,y,a,b], T.active k z := by
    simp [t.first.1.1,t.second.1.1,t.third.1,t.fourth.1]
  have h := few (b:=T.V) t.distinct (fun {z} v => T.inside (T.site (on z v))) (bill8 r k)
  simpa [bLoose r t.first,bLoose r t.second,bLow r t.third,bLow r t.fourth,m] using h

theorem TypeR.cost16 (t : T.TypeR k x y) : 16 ≤ total T.V (bill8 r k) := by
  have on : ∀ z∈[x,y], T.active k z := by simp [t.fst.1.1,t.snd.1.1]
  have h := few (b:=T.V) (show [x,y].Nodup by simp [t.ne])
    (fun {z} v => T.inside (T.site (on z v))) (bill8 r k)
  simpa [bHigh r t.fst,bHigh r t.snd] using h

theorem doubled8 (k : Nat) (x : X) : 2*T.units k x ≤ bill8 r k x := by
  by_cases m : T.active k x
  case neg => simp [units,bill8,m]
  rcases category m with h|h|h|h
  · rw [soloQ h,bSingle r h];decide
  · rw [mainQ h,bHigh r h];decide
  · rw [loanQ r h,bLow r h];decide
  rw [looseQ h,bLoose r h]
  repeat' first | decide | split

def surplus (r : Rule T) (k : Nat) (x : X) := bill8 r k x - 2*T.units k x

theorem tally (s : List X) (k : Nat) :
    total s (bill8 r k) = 2*total s (T.units k) + total s (surplus r k) := by
  induction s with
  | nil => simp
  | cons z s ih =>
    rw [t1,t1,t1]
    have := doubled8 r k z
    unfold surplus at *
    omega

theorem cost16 (g : T.fourDirections) (e : k∈T.E) : 16 ≤ total T.V (bill8 r k) := by
  by_cases low : T.q k ≤ 6
  · rcases (light r e low).2 with ⟨_,_,b⟩|⟨_,_,_,_,b⟩
    · exact b.cost16 r
    exact b.cost16 r
  have z : total T.V (bill8 r k) = 2*T.q k + total T.V (surplus r k) := tally r T.V k
  apply Classical.byContradiction
  intro bad
  have h : T.q k≤7 := by omega
  have u : total T.V (surplus r k)≤1 := by omega
  have small (x) (v : T.active k x) : surplus r k x ≤ 1 := by
    have w := few (show [x].Nodup by simp) (b:=T.V) (by simp [T.inside (T.site v)]) (surplus r k)
    simpa using Nat.le_trans w u
  have n (x) (a : T.major k x) : False := by
    have b := small x a.1.1
    simp [surplus,bHigh r a,mainQ a] at b
  have sp (x) (a : T.active k x) : T.splitAt k x := by
    by_cases b : ∃ j, j≠k ∧ T.active j x
    · exact ⟨a,b⟩
    have p : T.alone k x := ⟨a,b⟩
    have v := small x a
    simp [surplus,bSingle r p,soloQ p] at v
  obtain ⟨x,y,a,t⟩ := findSide r h e n sp
  have c (x : X) (v : T.loose k x) (p : ¬T.sharedThin k x) : 1≤surplus r k x := by
    simp [surplus,bLoose r v,looseQ v,p]
    split <;> decide
  have l := c x t.first (t.unshared r g)
  have m := c y t.second (t.rev.unshared r g)
  have on : ∀ z∈[x,y], z∈T.V := by
    simp [T.inside (T.site t.first.1.1),T.inside (T.site t.second.1.1)]
  have a0 := few (show [x,y].Nodup by simp [t.uv.1]) (b:=T.V) (fun {z} p => on _ p) (surplus r k)
  simp only [t1,t0] at a0
  omega

include r in
theorem planeBound (g : T.fourDirections) : 16*T.E.length ≤ 10*T.V.length := by
  have lower (s : List Nat) (c : s⊆T.E) :
      16*s.length ≤ total s (fun k => total T.V (bill8 r k)) := by
    induction s with
    | nil => simp
    | cons k s ih =>
      rw [t1,List.length_cons]
      have h := cost16 r g (c (List.mem_cons_self (a:=k)))
      have f := ih (fun {_} u => c (List.mem_cons_of_mem _ u))
      omega
  have upper (s : List X) :
      total s (fun x => total T.E (fun k => bill8 r k x)) ≤ 10*s.length := by
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [t1,List.length_cons]
      have h := supply10 r g x
      omega
  have h := lower T.E (fun {_} v => v)
  rw [exchange T.E T.V (bill8 r)] at h
  exact Nat.le_trans h (upper _)

#print axioms planeBound
end Flex.Board
