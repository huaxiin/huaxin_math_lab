import Physical
open Relay Relay.Mark
namespace StripBook.Higher

/-- A label records the shortest vertical prefixes we require a block
    to protect, and the two optional diagonal pairs L and R. -/
structure Face where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  l : Bool
  r : Bool
  deriving DecidableEq, BEq, Repr

def Face.height (u : Face) (x : Nat) :=
  if x = 0 then u.a else if x = 1 then u.b else if x = 2 then u.c else u.d

def Face.ok (u : Face) := ∀ x < 4, 2 ≤ u.height x ∧ u.height x ≤ 6
def Face.bar (u : Face) : Face :=
  ⟨8-u.a,8-u.b,8-u.c,8-u.d,!u.r,!u.l⟩
def Face.mirror (u : Face) : Face := ⟨u.d,u.c,u.b,u.a,u.r,u.l⟩
def standard : Face := ⟨4,4,4,4,true,false⟩
theorem Face.barAt (u : Face) (x : Nat) : u.bar.height x = 8 - u.height x := by
  simp only [height,bar]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
theorem Face.barOk {u : Face} (ok : u.ok) : u.bar.ok := by
  intro x hx
  have := ok x hx
  rw [barAt]
  omega

def vert (x k : Nat) := (List.range k).map (fun j => x+4*j)
def face (u : Face) : Family :=
  ((List.range 4).map fun x => vert x (u.height x)) ++
  ((if u.l then [[1,4]] else []) ++
    (if u.r then [[2,7]] else []) ++ [[2,5,8],[1,6,11]])

theorem standardFace (n : Nat) : tile n ++ face standard = endBlock n := by
  simp only [endBlock,List.append_assoc]
  rfl

theorem vShorter {p : Board Nat} {x a b : Nat} (h : a ≤ b) (r : held (vert x b) p) :
    held (vert x a) p := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact r _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hj) h),rfl⟩)

theorem faceBad {u : Face} {p : Board Nat} : bad (face u) p ↔
    (∃ x < 4, held (vert x (u.height x)) p) ∨
    (u.l = true ∧ held [1,4] p) ∨ (u.r = true ∧ held [2,7] p) ∨
    held [2,5,8] p ∨ held [1,6,11] p := by
  have ve : (∃ g, (∃ x, x<4 ∧ vert x (u.height x)=g) ∧ held g p) ↔
      (∃ x < 4, held (vert x (u.height x)) p) := by
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,t⟩
      exact ⟨x,hx,t⟩
    rintro ⟨x,hx,t⟩
    exact ⟨_,⟨x,hx,rfl⟩,t⟩
  cases h : u.l <;> cases k : u.r <;>
    simp [bad,face,h,k,or_and_right,exists_or,ve]

/-- Faces of the two blocks use the same column numbers. Row zero on
    either side is the row closest to the seam. -/
def crossing (p q : Board Nat) : Prop :=
  (∃ x < 4, ∃ s, 1 ≤ s ∧ s ≤ 6 ∧ held (vert x s) p ∧ held (vert x (7-s)) q) ∨
  (held [0] p ∧ held [1,6,11] q) ∨
  (held [1,4] p ∧ held [2,7] q) ∨
  (held [2,5,8] p ∧ held [3] q) ∨
  (held [3] p ∧ held [2,5,8] q) ∨
  (held [2,7] p ∧ held [1,4] q) ∨
  (held [1,6,11] p ∧ held [0] q)

theorem cutSafe {u : Face} {p q : Board Nat}
    (a : ¬ bad (face u) p) (b : ¬ bad (face u.bar) q) : ¬ crossing p q := by
  rw [faceBad] at a b
  rintro (⟨x,hx,s,_,_,t,z⟩ | ⟨_,v⟩ | ⟨v,w⟩ | ⟨v,_⟩ | ⟨_,v⟩ | ⟨v,w⟩ | ⟨v,_⟩)
  · by_cases e : u.height x ≤ s
    · exact a (.inl ⟨x,hx,vShorter e t⟩)
    exact b (.inl ⟨x,hx,vShorter (by rw [Face.barAt];omega) z⟩)
  · exact b (.inr (.inr (.inr (.inr v))))
  · cases c : u.l
    · exact b (.inr (.inr (.inl ⟨by simp [Face.bar,c],w⟩)))
    exact a (.inr (.inl ⟨c,v⟩))
  · exact a (.inr (.inr (.inr (.inl v))))
  · exact b (.inr (.inr (.inr (.inl v))))
  · cases c : u.r
    · exact b (.inr (.inl ⟨by simp [Face.bar,c],w⟩))
    exact a (.inr (.inr (.inl ⟨c,v⟩)))
  exact a (.inr (.inr (.inr (.inr v))))

abbrev Region := Board Nat → Prop
def possible (I : Region) (g : List Nat) := ∃ p, I p ∧ held g p
def single (I : Region) := ∀ x, possible I [x]

theorem everySingle {A I : Region} (c : Closed A I) : single I := by
  intro x
  obtain ⟨p,hp,m⟩ := c.play _ c.empty x rfl
  exact ⟨p,hp,fun y hy => (List.mem_singleton.mp hy).symm ▸ m.attack⟩

def separate (I J : Region) := ∀ p q, I p → J q → ¬ crossing p q
def protects (I : Region) (u : Face) := ∀ p, I p → ¬ bad (face u) p

theorem pickPrefix {I J : Region} (si : single I) (sj : single J)
    (avoid : separate I J) (x : Nat) (hx : x < 4) :
    ∃ a, (2 ≤ a ∧ a ≤ 6) ∧ ¬possible I (vert x a) ∧ ¬possible J (vert x (8-a)) := by
  have partner (s : Nat) (lo : 1 ≤ s) (hi : s ≤ 6)
      (t : possible I (vert x s)) : ¬possible J (vert x (7-s)) := by
    obtain ⟨p,hp,w⟩ := t
    rintro ⟨q,hq,v⟩
    exact avoid p q hp hq (.inl ⟨x,hx,s,lo,hi,w,v⟩)
  have one : vert x 1 = [x] := by simp [vert,List.range_succ]
  have t : possible I (vert x 1) := one.symm ▸ si x
  by_cases t2 : possible I (vert x 2)
  · by_cases t3 : possible I (vert x 3)
    · by_cases t4 : possible I (vert x 4)
      · by_cases t5 : possible I (vert x 5)
        · refine ⟨6,by decide,?_,partner 5 (by decide) (by decide) t5⟩
          intro six
          exact partner 6 (by decide) (by decide) six (show possible J (vert x 1) from one.symm ▸ sj x)
        exact ⟨5,by decide,t5,partner 4 (by decide) (by decide) t4⟩
      exact ⟨4,by decide,t4,partner 3 (by decide) (by decide) t3⟩
    exact ⟨3,by decide,t3,partner 2 (by decide) (by decide) t2⟩
  exact ⟨2,by decide,t2,partner 1 (by decide) (by decide) t⟩

theorem classify {I J : Region} (si : single I) (sj : single J) :
    separate I J ↔ ∃ u : Face, u.ok ∧ protects I u ∧ protects J u.bar := by
  classical
  constructor
  · intro h
    obtain ⟨a,ra,ia,ja⟩ := pickPrefix si sj h 0 (by decide)
    obtain ⟨b,rb,ib,jb⟩ := pickPrefix si sj h 1 (by decide)
    obtain ⟨c,rc,ic,jc⟩ := pickPrefix si sj h 2 (by decide)
    obtain ⟨d,rd,id',jd⟩ := pickPrefix si sj h 3 (by decide)
    let u : Face := ⟨a,b,c,d,decide (¬possible I [1,4]),decide (¬possible I [2,7])⟩
    obtain ⟨p0,i0,t0⟩ := si 0
    obtain ⟨p3,i3,t3⟩ := si 3
    obtain ⟨q0,j0,r0⟩ := sj 0
    obtain ⟨q3,j3,r3⟩ := sj 3
    refine ⟨u,?_,?_,?_⟩
    · intro x hx
      have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
      rcases e with rfl|rfl|rfl|rfl
      · exact ra
      · exact rb
      · exact rc
      exact rd
    · intro p ip v
      rcases faceBad.mp v with ⟨x,hx,k⟩|⟨l,k⟩|⟨r,k⟩|k|k
      · have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
        rcases e with rfl|rfl|rfl|rfl
        · exact ia ⟨p,ip,k⟩
        · exact ib ⟨p,ip,k⟩
        · exact ic ⟨p,ip,k⟩
        exact id' ⟨p,ip,k⟩
      · exact (show ¬ possible I [1,4] by simpa [u] using l) ⟨p,ip,k⟩
      · exact (show ¬ possible I [2,7] by simpa [u] using r) ⟨p,ip,k⟩
      · exact h _ _ ip j3 (.inr (.inr (.inr (.inl ⟨k,r3⟩))))
      exact h _ _ ip j0 (.inr (.inr (.inr (.inr (.inr (.inr ⟨k,r0⟩))))))
    intro q jq v
    rcases faceBad.mp v with ⟨x,hx,k⟩|⟨l,k⟩|⟨r,k⟩|k|k
    · have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
      rcases e with rfl|rfl|rfl|rfl
      · exact ja ⟨q,jq,k⟩
      · exact jb ⟨q,jq,k⟩
      · exact jc ⟨q,jq,k⟩
      exact jd ⟨q,jq,k⟩
    · obtain ⟨p,hp,v⟩ := (show possible I [2,7] by simpa [u,Face.bar] using l)
      exact h _ _ hp jq (.inr (.inr (.inr (.inr (.inr (.inl ⟨v,k⟩))))))
    · obtain ⟨p,hp,v⟩ := (show possible I [1,4] by simpa [u,Face.bar] using r)
      exact h _ _ hp jq (.inr (.inr (.inl ⟨v,k⟩)))
    · exact h _ _ i3 jq (.inr (.inr (.inr (.inr (.inl ⟨t3,k⟩)))))
    exact h _ _ i0 jq (.inr (.inl ⟨t0,k⟩))
  rintro ⟨u,_,s,t⟩ p q hp hq
  exact cutSafe (s _ hp) (t _ hq)

/-- Identical play on both sides forces the standard end, up to a
    left-right reflection. No assumption of a preselected cover is used. -/
theorem sameRule {I : Region} (si : single I) :
    separate I I ↔ protects I standard ∨ protects I standard.mirror := by
  constructor
  · intro h
    have no (p : Board Nat) (hp : I p) (x : Nat) (hx : x < 4)
        (v : held (vert x 4) p) : False :=
      h p p hp hp (.inl ⟨x,hx,4,by decide,by decide,v,vShorter (by decide) v⟩)
    obtain ⟨q0,h0,k0⟩ := si 0
    obtain ⟨q3,h3,k3⟩ := si 3
    have s {p} (hp : I p) (v : held [2,5,8] p) :=
      h p _ hp h3 (.inr (.inr (.inr (.inl ⟨v,k3⟩))))
    have t {p} (hp : I p) (v : held [1,6,11] p) :=
      h p _ hp h0 (.inr (.inr (.inr (.inr (.inr (.inr ⟨v,k0⟩))))))
    have four (x : Nat) : standard.height x = 4 := by simp [standard,Face.height]
    by_cases e : possible I [1,4]
    · obtain ⟨q,hq,k⟩ := e
      right
      intro p hp v
      rcases faceBad.mp v with ⟨x,hx,w⟩|⟨b,_⟩|⟨_,w⟩|w|w
      · exact no p hp x hx (by simpa [standard,Face.mirror,Face.height] using w)
      · contradiction
      · exact h q p hq hp (.inr (.inr (.inl ⟨k,w⟩)))
      · exact s hp w
      exact t hp w
    left
    intro p hp v
    rcases faceBad.mp v with ⟨x,hx,w⟩|⟨_,w⟩|⟨b,_⟩|w|w
    · exact no p hp x hx (by rwa [four] at w)
    · exact e ⟨p,hp,w⟩
    · contradiction
    · exact s hp w
    exact t hp w
  rintro (h|h) p q hp hq
  · exact cutSafe (h _ hp) (h _ hq)
  exact cutSafe (h _ hp) (h _ hq)

#print axioms classify
#print axioms sameRule
end StripBook.Higher

