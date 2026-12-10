import Init

/- A finite check underlying the conditional bound d(h) ≤ 2h − 2.
   The vertices of the four-hole position are 0, 1, 2, 3. -/
namespace FourVacancies

abbrev Edge := List Nat
abbrev Family := List Edge

def allPairs (vs : List Nat) : Family :=
  vs.flatMap fun i => (vs.filter (fun j => i < j)).map fun j => [i,j]

def disjoint (a b : Edge) : Bool := a.all fun x => !b.contains x

def validMatching : Family → Bool
  | [] => true
  | p :: tail => tail.all (disjoint p) && validMatching tail

def protects (m : Family) (g : Edge) : Bool := m.any fun p => p.all g.contains

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: tail => let xs := subsets tail; xs ++ xs.map (a :: ·)

def perfectFour : List Family :=
  [ [[0,1],[2,3]], [[0,2],[1,3]], [[0,3],[1,2]] ]

/- In a defensible position two distinct two-hole goals cannot overlap.
   Black could otherwise take the common point and make two threats.
   All three- and four-hole goals are included together in this check. -/
theorem disjoint_pairs_extend :
    (subsets (allPairs [0,1,2,3])).all (fun short =>
      !validMatching short || perfectFour.any fun m =>
        validMatching m && (short ++ [[0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,1,2,3]]).all (protects m)) = true := by decide +kernel

def matchings : List Nat → Nat → List Family
  | _, 0 => [[]]
  | free, n+1 => [[]] ++ (allPairs free).flatMap fun p =>
      (matchings (free.filter fun x => !p.contains x) n).map (p :: ·)

def defend : Nat → List Nat → Family → Bool
  | 0, _, gs => gs.isEmpty
  | n+1, free, gs => gs.isEmpty || free.all fun b =>
      let after := gs.map (fun g => g.filter (· != b))
      !after.any List.isEmpty && (free.erase b).any fun w =>
        defend n ((free.erase b).erase w) (after.filter fun g => !g.contains w)

def six : Family := [[0,1],[0,2,3],[1,2,4]]

theorem defensible_six : defend 3 [0,1,2,3,4,5] six = true := by decide +kernel
theorem unpairable_six :
    (matchings [0,1,2,3,4,5] 3).any (fun m => six.all (protects m)) = false := by decide +kernel

end FourVacancies
