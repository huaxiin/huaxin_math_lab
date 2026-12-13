import Cut
namespace StripBook

def loadNat (s : String) := s.toNat?.getD 0

def readLines (s : String) : List (List Nat) :=
  ((s.splitOn "\n").filter (fun t => !t.trimAscii.isEmpty)).map
    fun r => (r.trimAscii.toString.splitOn " ").map loadNat

def edge (n : Nat) : List Nat := (List.range 108).filter fun i => n.testBit i
def input (s : String) : List Family := (readLines s).map (fun row => row.tail.map edge)

def code : Nat → Option Side
  | 0 => none
  | j+1 => some (if j%2=0 then .inl (j/2) else .inr (j/2))

def lookup (S : List Family) (i : Nat) : Family := S[i]?.getD []

def All (S : List Family) := ∀ f ∈ S, Wins f

theorem found (S : List Family) (h : All S) (i : Nat) : Wins (lookup S i) := by
  unfold lookup
  cases t : S[i]? with
  | some f => exact h f (List.mem_of_getElem? t)
  | none =>
    change Wins []
    apply firstMove
    · simp
    · simp

def replies (S : List Family) (F : Family) (c : List Nat) : Bool :=
  F.all (fun g => !g.isEmpty) &&
  (F.flatten.eraseDups).all fun i =>
    let z := c[i]?.getD 0
    (i != z%256) && (residual F i (z%256) == lookup S (z/256))

theorem branching {S F c} (ok : replies S F c = true) (s : All S) : Wins F := by
  unfold replies at ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  apply firstMove
  · intro g hg
    simpa using List.all_eq_true.mp a g hg
  intro i hi
  have b' := List.all_eq_true.mp b i (by simpa using hi)
  let z := c[i]?.getD 0
  have h : i ≠ z%256 ∧ residual F i (z%256) = lookup S (z/256) := by simpa [z] using b'
  exact ⟨_,h.1,h.2.symm ▸ found S s (z/256)⟩

def step (S : List Family) (F : Family) : List Nat → Bool
  | 0::book => replies S F book
  | 1::i::d::j::t::cells => cutOK (cells.map code) (lookup S i) (lookup S j) F d t
  | _ => false

theorem stepSound {S F v} (ok : step S F v = true) (s : All S) : Wins F := by
  unfold step at ok
  split at ok
  · exact branching ok s
  · exact cut ok (found S s _) (found S s _)
  · contradiction

def parse (row : List Nat) : Family × List Nat :=
  let n := row.headD 0
  ((row.tail.take n).map edge,row.tail.drop n)

def valid (target : Family) (S : List Family) : List (List Nat) → Bool
  | [] => lookup S 0 == target
  | row::more =>
    let P := parse row
    step S P.1 P.2 && valid target (P.1::S) more

theorem sound {target S proof} (ok : valid target S proof = true) (s : All S) :
    Wins target := by
  induction proof generalizing S with
  | nil =>
    have e : lookup S 0 = target := by simpa [valid] using ok
    exact e ▸ found S s 0
  | cons row more ih =>
    simp only [valid,Bool.and_eq_true] at ok
    apply ih ok.2
    intro f hf
    rcases List.mem_cons.mp hf with rfl | mem
    · exact stepSound ok.1 s
    · exact s _ mem

/-- The actual board protected by the strategy. No outside input
    supplies this definition of horizontal, diagonal and vertical runs. -/
def tile (h : Nat) : Family :=
  (List.range h).map (fun y => (List.range 4).map fun x => x + 4*y) ++
  (List.range (h-3)).map (fun y => (List.range 4).map fun x => x + 4*(y+x)) ++
  (List.range (h-3)).map (fun y => (List.range 4).map fun x => x + 4*(y+3-x)) ++
  (List.range 4).flatMap (fun x => (List.range (h-6)).map fun y =>
    (List.range 7).map fun i => x+4*(y+i))

/-- Sort only the cells in each edge when comparing with the bitmask format. -/
def normalize (F : Family) := F.map fun e => e.mergeSort

theorem raw_of_normalized {F : Family} (a : Wins (normalize F)) : Wins F := by
  obtain ⟨I,c⟩ := a
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p h ⟨g,hg,v⟩
  exact c.safe p h ⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,fun i hi => v i (by simpa using hi)⟩

#print axioms sound
end StripBook

