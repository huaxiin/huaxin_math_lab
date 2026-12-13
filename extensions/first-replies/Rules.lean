import Locality
open Relay Relay.Mark
namespace Threats.Rules
open Correlation
universe u v
structure Rule (X : Type u) where
  need : List X
  extra : List X

variable {X : Type u} {Y : Type v}
def support (r : Rule X) := r.need ++ r.extra
def pattern (r : Rule X) : Pattern X := ⟨support r,fun i => i ∈ r.need⟩
def pool (rs : List (Rule X)) (t : Pattern X) := ∃ r ∈ rs, t = pattern r
def valid (rs : List (Rule X)) (p : Board X) : Bool :=
  rs.all fun r => !(r.need.all (fun i => p i == black) &&
                     r.extra.all (fun i => p i != white))
def liftR (f : Y → X) (r : Rule Y) : Rule X :=
  ⟨r.need.map f,r.extra.map f⟩

theorem ruleSpec (p : Board X) (r : Rule X) :
    Holds (pattern r) p ↔ (∀ i ∈ r.need, p i=black) ∧ (∀ i ∈ r.extra, p i≠white) := by
  constructor
  · intro h
    exact ⟨fun i m => (h i (List.mem_append_left _ m)).2 m,
      fun i m => (h i (List.mem_append_right _ m)).1⟩
  rintro ⟨a,b⟩ i hi
  refine ⟨?_,a i⟩
  rcases List.mem_append.mp hi with r|r
  · simp [a _ r]
  exact b _ r

theorem validSpec (rs : List (Rule X)) (p : Board X) :
    valid rs p = true ↔ Avoid (pool rs) p := by
  have iff : valid rs p = true ↔ ∀ r ∈ rs, ¬ Holds (pattern r) p := by
    have dem (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬P ∨ ¬Q) := by
      by_cases h : P <;> simp [h]
    simp [valid,ruleSpec,dem]
  rw [iff]
  constructor
  · rintro a _ ⟨r,k,rfl⟩
    exact a r k
  intro a r k
  exact a _ ⟨r,k,rfl⟩

theorem validLift (rs : List (Rule Y)) (p : Board X) (f : Y → X) :
    valid (rs.map (liftR f)) p = valid rs (p ∘ f) := by
  simp [valid,liftR,List.all_map,Function.comp_def]

structure Ready (rs : List (Rule X)) : Prop where
  empty : valid rs (fun _ => free)
  step : ∀ p, valid rs p → ∀ x, p x=free → ∃ q, valid rs q ∧ Turn p x q

theorem harmony {rs : List (Rule X)} (v : Ready rs) : ClosedUnder (pool rs) := by
  apply mustClose
  intro p h x hx
  obtain ⟨q,r,u⟩ := v.step p ((validSpec _ _).mpr h) x hx
  exact ⟨q,(validSpec _ _).mp r,u⟩

theorem transfer {rs : List (Rule Y)} (v : Ready rs) (f : Y → X)
    (inj : ∀ i j, f i=f j → i=j) : Ready (rs.map (liftR f)) := by
  classical
  constructor
  · rw [validLift]
    exact v.empty
  intro p h x e
  rw [validLift] at h
  by_cases inside : ∃ i, f i=x
  · obtain ⟨i,rfl⟩ := inside
    obtain ⟨q,g,u⟩ := v.step _ h i e
    let W := fun x => ∃ j, f j=x ∧ New (p ∘ f) q j
    let b := fun x => if x=f i then black else if W x then white else p x
    have lift (x) (hx : New p b x) : W x := by
      by_cases r : x=f i
      · have z := hx.2; simp [b,r] at z
      apply Classical.byContradiction
      intro none
      have z := hx.2; simp [b,r,none,hx.1] at z
    have eq : b ∘ f = q := by
      funext j
      by_cases a : j=i
      · subst j; simp [b,u.attack]
      have n : f j ≠ f i := fun e => a (inj j i e)
      rcases u.rest j a with t|t
      · have w : ¬ W (f j) := by
          rintro ⟨z,m,k⟩
          have y := inj z j m
          subst z
          cases k.2.symm.trans (t.trans k.1)
        simp [b,n,w,t]
      have w : W (f j) := ⟨j,rfl,t⟩
      simp [b,n,w,t.2]
    refine ⟨b,by rw [validLift,eq]; exact g, e,by simp [b],?_,?_⟩
    · intro z nz
      by_cases w : W z
      · right
        refine ⟨?_,by simp [b,nz,w]⟩
        obtain ⟨j,rfl,k⟩ := w
        exact k.1
      exact .inl (by simp [b,nz,w])
    intro a z w y
    obtain ⟨j,rfl,l⟩ := lift a w
    obtain ⟨k,rfl,m⟩ := lift z y
    exact congrArg f (u.unique j k l m)
  let b := fun z => if z=x then black else p z
  have eq : b ∘ f = p ∘ f := by
    funext j
    exact ite_eq_right (show f j ≠ x from fun e => inside ⟨j,e⟩)
  refine ⟨b,by rw [validLift,eq];exact h,e,by simp [b],
      fun i r => .inl (ite_eq_right r),?_⟩
  intro i j a _
  have u := a.2
  by_cases r : i=x <;> simp [b,r,a.1] at u

structure Piece (X : Type u) where
  tiles : List X
  rules : List (Rule X)
def fit (k : Piece X) := ∀ r ∈ k.rules, ∀ i ∈ support r, i ∈ k.tiles
def parts (cs : List (Piece X)) := cs.flatMap Piece.tiles
def book (cs : List (Piece X)) := cs.flatMap Piece.rules

theorem noShared {cs : List (Piece X)} (n : (parts cs).Nodup)
    {k j : Piece X} (a : k ∈ cs) (b : j ∈ cs) {x : X}
    (u : x ∈ k.tiles) (v : x ∈ j.tiles) : k=j := by
  induction cs with
  | nil => contradiction
  | cons t l ih =>
    obtain ⟨_,p,r⟩ := List.nodup_append.mp (show (t.tiles ++ parts l).Nodup from n)
    rcases List.mem_cons.mp a with e|e <;> rcases List.mem_cons.mp b with f|f
    · exact e.trans f.symm
    · subst k; exact False.elim (r _ u _ (List.mem_flatMap.mpr ⟨_,f,v⟩) rfl)
    · subst j; exact False.elim (r _ v _ (List.mem_flatMap.mpr ⟨_,e,u⟩) rfl)
    exact ih p e f

theorem sum {cs : List (Piece X)} (n : (parts cs).Nodup)
    (pieces : ∀ c ∈ cs, fit c ∧ Ready c.rules) :
    ClosedUnder (pool (book cs)) := by
  intro x ts l a
  have named (t) (h : t ∈ ts) :
      ∃ k ∈ cs, x ∈ k.tiles ∧ pool k.rules t := by
    obtain ⟨⟨r,m,rfl⟩,v,_⟩ := a t h
    obtain ⟨k,w,y⟩ := List.mem_flatMap.mp m
    exact ⟨k,w,(pieces k w).1 r y x v,r,y,rfl⟩
  obtain ⟨t,h⟩ := someMember l
  obtain ⟨k,m,v,_⟩ := named t h
  have all : common (pool k.rules) x ts := by
    intro b e
    obtain ⟨j,w,y,f⟩ := named b e
    have same := noShared n w m y v
    exact ⟨same ▸ f,(a b e).2⟩
  obtain ⟨q,⟨r,u,rfl⟩,g⟩ := harmony (pieces _ m).2 x ts l all
  exact ⟨_,⟨r,List.mem_flatMap.mpr ⟨_,m,u⟩,rfl⟩,g⟩

#print axioms transfer
#print axioms sum
end Threats.Rules

