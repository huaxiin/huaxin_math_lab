import Init

namespace QiziStrip

/-- Newest move first. The invariant describes positions immediately after
a defensive reply. The first conjunct checks safety before that reply. -/
def GuardsFrom {α : Type} (W : List α → Prop) (m₀ b₀ : List α) : Prop :=
  ∃ I : List α → List α → Prop, I m₀ b₀ ∧
    ∀ M B m, I M B → m ∉ M → m ∉ B →
      ¬ W (m :: M) ∧ ∃ b, b ≠ m ∧ b ∉ M ∧ b ∉ B ∧ I (m :: M) (b :: B)

def HasDefense {α : Type} (W : List α → Prop) : Prop := GuardsFrom W [] []

def project {α : Type} (k : Int) (l : List (Int × α)) : List α :=
  l.filterMap fun p => if p.1 = k then some p.2 else none

@[simp] theorem project_nil {α : Type} (k : Int) :
    project k ([] : List (Int × α)) = [] := rfl

@[simp] theorem project_self {α : Type} (k : Int) (v : α) (l) :
    project k ((k,v)::l) = v :: project k l := by simp [project]

theorem project_other {α : Type} {k j : Int} (h : j ≠ k) (v : α) (l) :
    project k ((j,v)::l) = project k l := by simp [project,h]

@[simp] theorem mem_project {α : Type} (v : α) (k : Int) (l) :
    v ∈ project k l ↔ (k,v) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨j,w⟩
    by_cases h : j=k
    · subst j; simp [ih]
    · rw [project_other h]; simp [ih, Ne.symm h]

def TiledWin {α : Type} (W : List α → Prop) (l : List (Int × α)) : Prop :=
  ∃ k : Int, W (project k l)

/-- Untouched blocks must be safe in all reachable positions, including
the empty block. This is automatic for a monotone winning condition. -/
theorem interleave {α : Type} {W : List α → Prop}
    (emptySafe : ¬W []) (h : HasDefense W) : HasDefense (TiledWin W) := by
  obtain ⟨I,hi,step⟩ := h
  refine ⟨fun M B => ∀ k, I (project k M) (project k B) ∧ ¬ W (project k M), ?_, ?_⟩
  · intro k; simpa using And.intro hi emptySafe
  · intro M B p inv pm pb
    rcases p with ⟨k,v⟩
    obtain ⟨safe,w,wv,wm,wb,next⟩ := step _ _ v (inv k).1
      (by simpa using pm) (by simpa using pb)
    refine ⟨?_, (k,w), ?_, ?_, ?_, ?_⟩
    · rintro ⟨j,bad⟩
      by_cases h : k=j
      · subst j; exact safe (by simpa using bad)
      · exact (inv j).2 (by simpa [project_other h] using bad)
    · simpa using wv
    · simpa using wm
    · simpa using wb
    · intro j
      by_cases h : k=j
      · subst j; simpa using And.intro next safe
      · simpa [project_other h] using inv j

/-- Simulate a larger board. Extra real defensive stones can only cut
the attacker's available moves. This also allows an arbitrary defensive
head start, used in the ordinary two-sided game. -/
theorem restrictDefense {α β : Type} (f : α → β) (inj : Function.Injective f)
    {W : List β → Prop} {V : List α → Prop}
    (transfer : ∀ M, V M → W (M.map f))
    (fresh : ∀ l : List α, ∃ p, p ∉ l)
    (h : HasDefense W) (extra : List α) : GuardsFrom V [] extra := by
  classical
  obtain ⟨I, init, step⟩ := h
  refine ⟨fun M B => ∃ T, I (M.map f) T ∧ ∀ x, f x ∈ T → x ∈ B, ?_, ?_⟩
  · exact ⟨[], init, by simp⟩
  · intro M B m inv hm hmb
    obtain ⟨T,ht,sub⟩ := inv
    have mm : f m ∉ M.map f := by
      rintro hx
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hx
      exact hm (inj eq ▸ hx)
    obtain ⟨safe,r,rm,rM,rT,nx⟩ :=
      step _ _ _ ht mm (fun hr => hmb (sub m hr))
    refine ⟨fun bad => safe (transfer _ bad), ?_⟩
    by_cases real : ∃ z, f z = r ∧ z ∉ B
    · obtain ⟨z,rz,hB⟩ := real
      refine ⟨z, ?_, ?_, hB, r :: T, nx, ?_⟩
      · intro eq; subst z; exact rm rz.symm
      · intro hx; exact rM (rz ▸ List.mem_map.mpr ⟨z,hx,rfl⟩)
      · intro x h
        rcases List.mem_cons.mp h with eq | old
        · exact List.mem_cons.mpr (.inl (inj (eq.trans rz.symm)))
        · exact List.mem_cons_of_mem _ (sub x old)
    · obtain ⟨z,hz⟩ := fresh (m :: (M ++ B))
      simp only [List.mem_cons, List.mem_append, not_or] at hz
      refine ⟨z,hz.1,hz.2.1,hz.2.2,r::T,nx,?_⟩
      intro x mem
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp mem with eq | old
      · exact Classical.byContradiction (fun outside => real ⟨x,eq,outside⟩)
      · exact sub x old

abbrev Cell (h : Nat) := Int × Fin h
/-- Horizontal advance is 1 for a transverse win and 0 for a vertical win.
Slopes are in {-1,0,1}; a vertical win always advances by +1 row. -/
def stripWin {h : Nat} (M : List (Cell h)) : Prop :=
  (∃ a c : Int, ∀ j : Fin 7, ∃ p ∈ M, p.1 = a ∧ (p.2.val : Int) = c+j.val) ∨
  (∃ a c s : Int, (s = -1 ∨ s = 0 ∨ s = 1) ∧
      ∀ j : Fin 7, ∃ p ∈ M, p.1 = a+j.val ∧ (p.2.val : Int) = c+s*j.val)

def cross (y : Nat) (s : Int) : List (Fin 44) :=
  (List.finRange 4).map fun x => Fin.ofNat 44 (4 * ((y : Int)+s*x.val).toNat + x.val)

def vertical (x y : Nat) : List (Fin 44) :=
  (List.finRange 7).map fun j => Fin.ofNat 44 (4*(y+j.val)+x)

def tileWindows : List (List (Fin 44)) :=
  ((List.range 11).flatMap fun (y : Nat) =>
    ([-1,0,1] : List Int).filterMap fun s =>
      if 0 ≤ (y : Int)+s*3 ∧ (y : Int)+s*3 < 11 then some (cross y s) else none) ++
  ((List.range 4).flatMap fun x => (List.range 5).map (vertical x))

def tileWin (M : List (Fin 44)) : Prop :=
  ∃ e ∈ tileWindows, ∀ p ∈ e, p ∈ M

theorem cross_mem {y : Nat} {s : Int} (ys : y < 11)
    (hs : s = -1 ∨ s = 0 ∨ s = 1)
    (hy : 0 ≤ (y:Int)+s*3 ∧ (y:Int)+s*3 < 11) : cross y s ∈ tileWindows := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨y, List.mem_range.mpr ys, ?_⟩
  exact List.mem_filterMap.mpr ⟨s, by simpa using hs, by simp [hy]⟩

theorem vertical_mem {x y : Nat} (hx : x < 4) (hy : y < 5) :
    vertical x y ∈ tileWindows := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩

theorem tile_empty_safe : ¬tileWin [] := by
  rintro ⟨e,mem,all⟩
  have notEmpty : ∀ g ∈ tileWindows, g ≠ [] := by decide
  cases e with
  | nil => exact notEmpty _ mem rfl
  | cons v vs => exact List.not_mem_nil (all v (List.mem_cons_self ..))

def encode {h : Nat} (p : Cell h) : Int × Fin 44 :=
  (p.1/4, Fin.ofNat 44 (4*p.2.val+(p.1%4).toNat))

theorem encode_inj {h : Nat} (small : h ≤ 11) :
    Function.Injective (@encode h) := by
  rintro ⟨a,ya⟩ ⟨b,yb⟩ eq
  have key : a/4 = b/4 := congrArg Prod.fst eq
  have id := congrArg (fun p : Int × Fin 44 => p.2.val) eq
  change (4*ya.val+(a%4).toNat)%44 = (4*yb.val+(b%4).toNat)%44 at id
  have ha : ya.val < h := ya.isLt
  have hb : yb.val < h := yb.isLt
  have row : ya.val = yb.val := by omega
  have loc : a = b := by omega
  exact Prod.ext loc (Fin.ext row)

theorem globalCovers {h : Nat} (small : h ≤ 11) {M : List (Cell h)} (wins : stripWin M) :
    TiledWin tileWin (M.map encode) := by
  rcases wins with ⟨a,c,all⟩ | ⟨a,c,s,hs,all⟩
  · obtain ⟨p₀,_,_,y₀⟩ := all 0
    obtain ⟨p₆,_,_,y₆⟩ := all 6
    have hc : c ≥ 0 := by change ↑p₀.2.val = c + 0 at y₀; omega
    have hc' : c.toNat < 5 := by
      change ↑p₆.2.val = c + 6 at y₆; have := p₆.2.isLt; omega
    let x := (a%4).toNat
    refine ⟨a/4, vertical x c.toNat, vertical_mem (by dsimp [x]; omega) hc', ?_⟩
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨p,hp,px,py⟩ := all j
    apply (mem_project ..).mpr
    refine List.mem_map.mpr ⟨p,hp,?_⟩
    apply Prod.ext
    · change p.1/4 = a/4; rw [px]
    · change Fin.ofNat 44 (4*p.2.val+(p.1%4).toNat) = _
      rw [px]
      have hrow : p.2.val = c.toNat+j.val := by omega
      rw [hrow]
  · let k := (a+3)/4
    let o := 4*k-a
    have ho : 0 ≤ o ∧ o ≤ 3 := by dsimp [o,k]; omega
    let y := c+s*o
    let idx (j : Fin 4) : Fin 7 := ⟨o.toNat + j.val, by have := j.isLt; omega⟩
    have ys (j : Fin 4) : ∃ p ∈ M, p.1=4*k+(j.val:Int) ∧ (p.2.val : Int)=y+s*j.val := by
      obtain ⟨p,hp,px,py⟩ := all (idx j)
      have sh : (((idx j).val : Nat) : Int) = o+j.val := by dsimp [idx]; omega
      rw [sh] at px py
      refine ⟨p,hp,?_,?_⟩
      · dsimp [o] at px; omega
      · simpa [y,Int.mul_add,Int.add_assoc] using py
    obtain ⟨p₀,_,_,py₀⟩ := ys 0
    obtain ⟨p₃,_,_,py₃⟩ := ys 3
    change ↑p₀.2.val = y+s*0 at py₀
    change ↑p₃.2.val = y+s*3 at py₃
    have hy : 0 ≤ y ∧ y < 11 := by simp at py₀; have := p₀.2.isLt; omega
    have hy' : 0 ≤ y+s*3 ∧ y+s*3 < 11 := by have := p₃.2.isLt; omega
    have ycast : (y.toNat : Int) = y := by omega
    refine ⟨k,cross y.toNat s, cross_mem (by omega) hs (by simpa [ycast] using hy'),?_⟩
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨p,hp,px,py⟩ := ys j
    have hj := j.isLt
    have xidx : (p.1%4).toNat = j.val := by omega
    have yidx : (((y.toNat : Int)+s*j.val).toNat) = p.2.val := by rw [ycast, ←py]; simp
    apply (mem_project ..).mpr
    refine List.mem_map.mpr ⟨p,hp,?_⟩
    exact Prod.ext (show p.1/4 = k by omega) (by dsimp [encode]; rw [xidx,yidx])

theorem stripFresh {h : Nat} (pos : 0 < h) (L : List (Cell h)) :
    ∃ x, x ∉ L := by
  have bound (L : List (Cell h)) : ∃ n : Int, ∀ p ∈ L, p.1 < n := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons p tail ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max (p.1+1) n, ?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have := h q mem; omega
  obtain ⟨n,hn⟩ := bound L
  let p : Cell h := (n, ⟨0,pos⟩)
  refine ⟨p,fun mem => ?_⟩
  have absurd : n<n := hn p mem
  omega

/-- The two clauses are the second player's non-loss strategy, and the
first player's dual blocking strategy starting after their opening stone.
Two-sided play stops if either player wins earlier. -/
def StrongDraw {α : Type} (W : List α → Prop) : Prop :=
  HasDefense W ∧ ∃ opening : α, GuardsFrom W [] [opening]

/-- A winning local certificate yields both non-loss strategies for every
strip of heights 1..11. Intermediate moves are checked before replying. -/
theorem stripResult {h : Nat} (pos : 0 < h) (small : h ≤ 11)
    (localDefense : HasDefense tileWin) : StrongDraw (@stripWin h) := by
  have tiled := interleave tile_empty_safe localDefense
  have forExtras (extra : List (Cell h)) : GuardsFrom (@stripWin h) [] extra :=
    restrictDefense (@encode h) (encode_inj small)
      (fun _ win => globalCovers small win) (stripFresh pos) tiled extra
  exact ⟨forExtras [], (0,⟨0,pos⟩), forExtras _⟩

end QiziStrip

