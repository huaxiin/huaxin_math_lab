import Geometry

namespace QiziStrip

/-- A total static pairing suffices when every win contains an entire pair. -/
theorem staticDefense {α : Type} (W : List α → Prop) (f : α → α)
    (back : ∀ p, f (f p) = p) (distinct : ∀ p, f p ≠ p)
    (cover : ∀ M, W M → ∃ u ∈ M, f u ∈ M) : HasDefense W := by
  have inj : Function.Injective f := by
    intro u v eq
    simpa only [back] using congrArg f eq
  let I (M B : List α) : Prop := B = M.map f ∧ ∀ u ∈ M, f u ∉ M
  refine ⟨I, ⟨rfl, by simp⟩, ?_⟩
  intro M B p inv hp hb
  obtain ⟨rfl, old⟩ := inv
  have fpM : f p ∉ M := by
    intro hf
    apply hb
    exact List.mem_map.mpr ⟨f p,hf,back p⟩
  have fpB : f p ∉ M.map f := by
    intro hh
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hh
    exact hp (inj eq ▸ hu)
  have intact : ∀ u ∈ p::M, f u ∉ p::M := by
    intro u hu hfu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (List.mem_cons.mp hfu).elim (distinct _) fpM
    · rcases List.mem_cons.mp hfu with he | he
      · exact hb (List.mem_map.mpr ⟨u,hu,he⟩)
      · exact old u hu he
  refine ⟨?_,f p,distinct p,fpM,fpB,rfl,intact⟩
  intro bad
  obtain ⟨u,hu,hfu⟩ := cover _ bad
  exact intact u hu hfu

/-- Pair columns 2i and 2i+1 independently in each row (including x<0). -/
def rowMate {h : Nat} (p : Cell h) : Cell h :=
  (if p.1 % 2 = 0 then p.1+1 else p.1-1,p.2)

theorem rowMate_back {h : Nat} (p : Cell h) : rowMate (rowMate p) = p := by
  apply Prod.ext
  · simp only [rowMate]; split <;> split <;> omega
  · rfl

theorem rowMate_ne {h : Nat} (p : Cell h) : rowMate p ≠ p := by
  intro eq
  have hx := congrArg Prod.fst eq
  simp only [rowMate] at hx
  split at hx <;> omega

theorem horizontalPair {h : Nat} (M : List (Cell h)) (a c : Int)
    (row : ∀ j : Fin 7, ∃ p ∈ M, p.1 = a+j.val ∧ (p.2.val:Int) = c) :
    ∃ u ∈ M, rowMate u ∈ M := by
  let i : Fin 7 := if a%2=0 then 0 else 1
  let j : Fin 7 := if a%2=0 then 1 else 2
  obtain ⟨u,um,ux,uy⟩ := row i
  obtain ⟨v,vm,vx,vy⟩ := row j
  have ev : u.1 % 2 = 0 ∧ v.1 = u.1+1 := by
    by_cases ha : a%2=0 <;> simp [i,j,ha] at ux vx <;> omega
  have eq : rowMate u = v := by
    apply Prod.ext
    · simpa [rowMate,ev.1] using ev.2.symm
    · apply Fin.ext
      change u.2.val = v.2.val
      omega
  exact ⟨u,um,eq ▸ vm⟩

/-- Height at most six leaves only horizontal seven-windows. -/
theorem thinWindowPair {h : Nat} (low : h≤6) (M : List (Cell h)) (win : stripWin M) :
    ∃ u ∈ M, rowMate u ∈ M := by
  rcases win with ⟨a,c,run⟩ | ⟨a,c,s,direction,run⟩
  · obtain ⟨p,_,_,y⟩ := run 0
    obtain ⟨q,_,_,z⟩ := run 6
    change (p.2.val : Int) = c+0 at y
    change (q.2.val : Int) = c+6 at z
    have := q.2.isLt
    omega
  · obtain ⟨p,_,_,y⟩ := run 0
    obtain ⟨q,_,_,z⟩ := run 6
    change (p.2.val : Int) = c+s*0 at y
    change (q.2.val : Int) = c+s*6 at z
    have hp := p.2.isLt; have hq := q.2.isLt
    rcases direction with rfl | rfl | rfl
    · simp at y z; omega
    · exact horizontalPair M a c (fun j => by simpa using run j)
    · simp at y z; omega

theorem thinDefense {h : Nat} (low : h≤6) : HasDefense (@stripWin h) :=
  staticDefense _ rowMate rowMate_back rowMate_ne (thinWindowPair low)

#print axioms thinDefense
end QiziStrip
