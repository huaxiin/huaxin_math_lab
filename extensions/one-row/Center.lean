import Steps
open Relay Relay.Mark
namespace StripBook.Higher.Jagged


/-- kind = 0 for a left pair, 1 for a right pair, 2 for a triple. -/
abbrev Flag := Nat × Nat
def flags : List Flag := (List.range 4).flatMap fun i =>
  [(i,0),(i,1),(i,2)]

def cells (f : Flag) :=
  if f.2=0 then [f.1,4] else if f.2=1 then [f.1,5] else [f.1,4,5]

def permits (s : Grip) (f : Flag) : Bool :=
  if f.2=0 then s.1==f.1 else if f.2=1 then s.2==f.1 else
  s.1==f.1 || s.2==f.1 || s==(4,4)

def subsets {α} : List α → List (List α)
  | [] => [[]]
  | x::xs => let tail := subsets xs; tail ++ tail.map (x::·)

theorem takeSome {α} (p : α → Bool) (l : List α) : l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    unfold subsets
    rw [List.filter_cons]
    by_cases h : p x = true
    · rw [ite_eq_left h]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    rw [ite_eq_right h]
    exact List.mem_append.mpr (.inl ih)

/- Direct forks and a two-step fork after the forced response. -/
def forks : List AttackRow :=
  let r := List.range 4
  let double := r.map fun i => (⟨[[i,4],[i,5]],[256+i,0,1]⟩ : AttackRow)
  let wing := [4,5].flatMap fun z => r.flatMap fun i =>
    r.flatMap fun j =>
      if i=j then [] else
        let simple : AttackRow := ⟨[[i,z],[j,z]],[256+z,0,1]⟩
        let deep := (r.filter fun k => (j < k) && k != i).map fun k =>
          (⟨[[i,z],[j,4,5],[k,4,5]],[256+z,0,256+(9-z),1,2]⟩ : AttackRow)
        simple::deep
  double++wing

def fitsOne (t : List Flag) : Bool :=
  (grips.any fun s => t.all (permits s)) ||
  (forks.any fun a => easier a.sample (t.map cells))

def checkFlags (startList tail : List Flag) : Prop :=
  (subsets tail).all (fun t => fitsOne (startList ++ t)) = true

theorem joinFlags {p xs : List Flag} {x : Flag} (a : checkFlags p xs)
    (b : checkFlags (p++[x]) xs) : checkFlags p (x::xs) := by
  unfold checkFlags at *
  simp only [subsets,List.all_append, Bool.and_eq_true]
  refine ⟨a,List.all_eq_true.mpr ?_⟩
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  simpa using List.all_eq_true.mp b _ hk

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
theorem forkCheck : forks.all (fun a => Attack.confirms a.sample a.code) = true := by decide +kernel
theorem middle0 : checkFlags [] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle1 : checkFlags [(0,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle2 : checkFlags [(0,1)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle3 : checkFlags [(0,0),(0,1)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle4 : checkFlags [(0,2)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle5 : checkFlags [(0,0),(0,2)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle6 : checkFlags [(0,1),(0,2)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle7 : checkFlags [(0,0),(0,1),(0,2)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle8 : checkFlags [(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle9 : checkFlags [(0,0),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle10 : checkFlags [(0,1),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle11 : checkFlags [(0,0),(0,1),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle12 : checkFlags [(0,2),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle13 : checkFlags [(0,0),(0,2),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle14 : checkFlags [(0,1),(0,2),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem middle15 : checkFlags [(0,0),(0,1),(0,2),(1,0)] [(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := by unfold checkFlags; decide +kernel
theorem centerCheck : forks.all (fun a => Attack.confirms a.sample a.code) = true ∧
    (subsets flags).all fitsOne = true := by
  have all : checkFlags [] [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)] := (joinFlags (joinFlags (joinFlags (joinFlags middle0 middle8) (joinFlags middle4 middle12)) (joinFlags (joinFlags middle2 middle10) (joinFlags middle6 middle14))) (joinFlags (joinFlags (joinFlags middle1 middle9) (joinFlags middle5 middle13)) (joinFlags (joinFlags middle3 middle11) (joinFlags middle7 middle15))))
  exact ⟨forkCheck,all⟩
#print axioms centerCheck
def approved (s : Grip) (H : Family) :=
  ∀ f ∈ flags, lower [cells f] H → permits s f = true

theorem profile {H : Family} (h : Wins H) :
    ∃ s ∈ grips, approved s H := by
  let p := fun f => easier [cells f] H
  let t := flags.filter p
  have a := centerCheck
  have b := List.all_eq_true.mp a.2 t (takeSome p flags)
  rcases Bool.or_eq_true_iff.mp b with x|x
  · obtain ⟨s,hs,z⟩ := List.any_eq_true.mp x
    exact ⟨s,hs,fun f hf v => List.all_eq_true.mp z f (List.mem_filter.mpr ⟨hf,v⟩)⟩
  obtain ⟨g,hg,r⟩ := List.any_eq_true.mp x
  have u : lower (t.map cells) H := by
    apply lower.iff.mpr
    intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    have c : lower [cells f] H := (List.mem_filter.mp hf).2
    exact lower.iff.mp c _ (by simp)
  exact False.elim (Attack.sound (List.all_eq_true.mp a.1 g hg) (relax (lower.trans r u) h))

/-- The cover is stated directly, prior to any normalization of the middle.
    Families consist of the targets that each strategy undertakes to guard. -/
def touches (F G H : Family) (g : List Nat) : Prop :=
  let l := lpart g
  let r := rpart g
  let x := col g
  lower [l] F ∨ lower [r] G ∨
  (lower [0::l] F ∧ lower [[x,4]] H) ∨
  (lower [0::r] G ∧ lower [[x,5]] H) ∨
  (lower [0::l] F ∧ lower [0::r] G ∧ lower [[x,4,5]] H)

def CoversRow (F G H : Family) :=
  lower [[0,1,2,3]] H ∧ ∀ g ∈ lines, touches F G H g

theorem minLength {F : Family} {g : List Nat} (w : Wins F) (r : lower [g] F) :
    2 ≤ g.length := by
  by_cases le : 2 ≤ g.length
  · exact le
  obtain ⟨I,c⟩ := relax r w
  have t : (Attack.unfilled g []).length ≤ 1 := by
    unfold Attack.unfilled
    apply Nat.le_trans (List.length_filter_le _ _)
    omega
  exact False.elim (Attack.one (F:=[g]) (by simp) t I c _ c.empty (by simp [held]) (fun _ _ => rfl))

theorem raised {F : Family} {g : List Nat} {p q : Nat} (h : lower [g] F) :
    lower [give g p q] F := by
  have z : lower [give g p q] [g] := by
    apply lower.iff.mpr
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨g,by simp,fun i hi => by unfold give; split <;> simp [hi]⟩
  exact z.trans h

theorem leftOK {g : List Nat} {F G : Family} {xs : List Obligation}
    (w : Wins F) (h : lower [g] F) (mem : ∀ k ∈ plain g, k ∈ xs) :
    ∃ c ∈ xs, meets F G c :=
  ⟨⟨[g],[]⟩,mem _ (by simp [plain,minLength w h]),h,lower.empty G⟩
theorem rightOK {g : List Nat} {F G : Family} {xs : List Obligation}
    (w : Wins G) (h : lower [g] G) (mem : ∀ k ∈ opposite g, k ∈ xs) :
    ∃ c ∈ xs, meets F G c :=
  ⟨⟨[],[g]⟩,mem _ (by simp [opposite,minLength w h]),lower.empty F,h⟩

theorem underFour : lines.all (fun g => decide (col g < 4)) = true := by decide +kernel

theorem assign {s : Grip} {F G H : Family} (x : Wins F) (y : Wins G) (z : approved s H)
    (r : CoversRow F G H) : satisfies s F G := by
  intro g hg
  have c := r.2 g hg
  have i := of_decide_eq_true (List.all_eq_true.mp underFour g hg)
  have inF (j : Nat) (h : j=0 ∨ j=1 ∨ j=2) : (col g,j) ∈ flags := by
    apply List.mem_flatMap.mpr
    exact ⟨col g,List.mem_range.mpr i,by simp [h]⟩
  have left (h : lower [give (lpart g) s.1 (col g)] F) (t : s≠(4,4)) :
      ∃ u ∈ options s g, meets F G u := by
    apply leftOK x h
    intro k hk
    simp only [options,ite_eq_right t]
    exact List.mem_append.mpr (.inl hk)
  have right (h : lower [give (rpart g) s.2 (col g)] G) (t : s≠(4,4)) :
      ∃ u ∈ options s g, meets F G u := by
    apply rightOK y h
    intro k hk
    simp only [options,ite_eq_right t]
    exact List.mem_append.mpr (.inr hk)
  rcases c with a|a|⟨a,b⟩|⟨a,b⟩|⟨a,b,e⟩
  · by_cases t : s=(4,4)
    · apply leftOK x a
      intro k hk
      simp [options,t,hk]
    exact left (raised a) t
  · by_cases t : s=(4,4)
    · apply rightOK y a
      intro k hk
      simp [options,t,hk]
    exact right (raised a) t
  · have t := z _ (inF 0 (by decide)) b
    have l : s.1=col g := by simpa [permits] using t
    apply left (by simpa [give,l] using a)
    rintro rfl
    simp at l
    omega
  · have t := z _ (inF 1 (by decide)) b
    have l : s.2=col g := by simpa [permits] using t
    apply right (by simpa [give,l] using a)
    rintro rfl
    simp at l
    omega
  have t := z _ (inF 2 (by decide)) e
  by_cases same : s=(4,4)
  · have h1 : 1 ≤ (lpart g).length := by have := minLength x a; simp at this; omega
    have h2 : 1 ≤ (rpart g).length := by have := minLength y b; simp at this; omega
    refine ⟨⟨[0::lpart g],[0::rpart g]⟩,?_,a,b⟩
    simp [options,same,shared,h1,h2]
  have u : s.1=col g ∨ s.2=col g := by simpa [permits,same] using t
  rcases u with l|l
  · exact left (by simpa [give,l] using a) same
  exact right (by simpa [give,l] using b) same

theorem subGoals {a b : Family} (w : Wins (a ++ b)) : Wins b := by
  have u : lower b (a++b) :=
    lower.iff.mpr (fun g hg => ⟨g,List.mem_append.mpr (.inr hg),fun _ r => r⟩)
  exact relax u w

theorem oneTransfer {F G H : Family}
    (x : Wins (localTile++F)) (y : Wins (localTile++G)) (z : Wins H)
    (k : CoversRow F G H) : Enough F G := by
  obtain ⟨s,hs,a⟩ := profile z
  exact unique hs x y (assign (subGoals x) (subGoals y) a k)

#print axioms oneTransfer
end StripBook.Higher.Jagged


