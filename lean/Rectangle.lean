import Geometry

namespace QiziStrip

/-- Finite boards may become full immediately after a Maker move. The
    terminal alternative requires that every single cell is already occupied. -/
def FiniteDefense {α : Type} (W : List α → Prop) : Prop :=
  ∃ I : List α → List α → Prop, I [] [] ∧
    ∀ M B m, I M B → m ∉ M → m ∉ B →
    ¬ W (m::M) ∧
      ((∀ p : α, p = m ∨ p ∈ M ∨ p ∈ B) ∨
       ∃ b, b ≠ m ∧ b ∉ M ∧ b ∉ B ∧ I (m::M) (b::B))

theorem finiteRestrict {α β : Type} (f : α → β) (inj : Function.Injective f)
    {W : List β → Prop} {V : List α → Prop}
    (transfer : ∀ M, V M → W (M.map f)) (h : HasDefense W) :
    FiniteDefense V := by
  classical
  obtain ⟨I, init, step⟩ := h
  refine ⟨fun M B => ∃ T, I (M.map f) T ∧ ∀ x, f x ∈ T → x ∈ B, ?_, ?_⟩
  · exact ⟨[], init, by simp⟩
  · intro M B m inv hm hmb
    obtain ⟨T,ht,sub⟩ := inv
    have mm : f m ∉ M.map f := by
      intro hx
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hx
      exact hm (inj eq ▸ hx)
    obtain ⟨safe,r,rm,rM,_,nx⟩ := step _ _ _ ht mm (fun hr => hmb (sub m hr))
    refine ⟨fun bad => safe (transfer _ bad), ?_⟩
    by_cases full : ∀ p : α, p = m ∨ p ∈ M ∨ p ∈ B
    · exact Or.inl full
    · right
      by_cases real : ∃ z, f z = r ∧ z ∉ B
      · obtain ⟨z,rz,hB⟩ := real
        refine ⟨z, ?_, ?_, hB, r :: T, nx, ?_⟩
        · intro eq; subst z; exact rm rz.symm
        · intro hx; exact rM (rz ▸ List.mem_map.mpr ⟨z,hx,rfl⟩)
        · intro x h
          rcases List.mem_cons.mp h with eq | old
          · exact List.mem_cons.mpr (.inl (inj (eq.trans rz.symm)))
          · exact List.mem_cons_of_mem _ (sub x old)
      · simp only [Classical.not_forall, not_or] at full
        obtain ⟨z,hz,hmM,hmB⟩ := full
        refine ⟨z,hz,hmM,hmB,r::T,nx,?_⟩
        intro x mem
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp mem with eq | old
        · exact Classical.byContradiction (fun outside => real ⟨x,eq,outside⟩)
        · exact sub x old

abbrev RectCell (w h : Nat) := Fin w × Fin h
def intoStrip {w h : Nat} (p : RectCell w h) : Cell h := ((p.1.val : Int),p.2)
def intoSwappedStrip {w h : Nat} (p : RectCell w h) : Cell w := ((p.2.val : Int),p.1)

/-- A rectangle inherits the ordinary horizontal, vertical and two diagonal
    winning lines from the strip with the same row coordinates. -/
def rectWin {w h : Nat} (M : List (RectCell w h)) := stripWin (M.map intoStrip)

theorem intoStrip_injective {w h : Nat} : Function.Injective (@intoStrip w h) := by
  intro p q eq
  apply Prod.ext
  · apply Fin.ext
    have hh : (p.1.val : Int) = (q.1.val : Int) := congrArg Prod.fst eq
    omega
  · exact congrArg (fun v : Cell h => v.2) eq

theorem intoSwappedStrip_injective {w h : Nat} :
    Function.Injective (@intoSwappedStrip w h) := by
  intro p q eq
  apply Prod.ext
  · exact congrArg (fun v : Cell w => v.2) eq
  · apply Fin.ext
    have hh : (p.2.val : Int) = (q.2.val : Int) := congrArg Prod.fst eq
    omega

theorem swappedWin {w h : Nat} (M : List (RectCell w h)) (win : rectWin M) :
    stripWin (M.map intoSwappedStrip) := by
  have transposePoint {x y : Int}
      (ex : ∃ p ∈ M.map intoStrip, p.1 = x ∧ (p.2.val : Int) = y) :
      ∃ q ∈ M.map intoSwappedStrip, q.1 = y ∧ (q.2.val : Int) = x := by
    obtain ⟨_,hp,px,py⟩ := ex
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,py,px⟩
  rcases win with ⟨a,c,run⟩ | ⟨a,c,s,hs,run⟩
  · right
    refine ⟨c,a,0,by simp,fun j => ?_⟩
    simpa using transposePoint (run j)
  · rcases hs with rfl | rfl | rfl
    · right
      refine ⟨c-6,a+6,-1,by simp,fun j => ?_⟩
      let i : Fin 7 := ⟨6-j.val,by have := j.isLt; omega⟩
      obtain ⟨q,hq,qx,qy⟩ := transposePoint (run i)
      have hi : (i.val : Int) + (j.val : Int) = 6 := by
        dsimp [i]; have := j.isLt; omega
      refine ⟨q,hq,?_,?_⟩ <;> simp_all <;> omega
    · left
      exact ⟨c,a,fun j => by simpa using transposePoint (run j)⟩
    · right
      exact ⟨c,a,1,by simp,fun j => by simpa using transposePoint (run j)⟩

/-- Rectangles with either short side at most 11. The strip premise is the
    already established infinite-strip theorem, instantiated by the caller. -/
theorem rectangleResult {w h : Nat} (pw : 0 < w) (ph : 0 < h)
    (small : w ≤ 11 ∨ h ≤ 11)
    (strips : ∀ n, 0<n → n≤11 → HasDefense (@stripWin n)) :
    FiniteDefense (@rectWin w h) := by
  rcases small with sw | sh
  · exact finiteRestrict _ intoSwappedStrip_injective swappedWin (strips w pw sw)
  · exact finiteRestrict _ intoStrip_injective (fun _ hx => hx) (strips h ph sh)

end QiziStrip
