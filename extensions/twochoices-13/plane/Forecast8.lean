import PlayTree
noncomputable section
open Classical
namespace Flex.Grid.Patch.Plan
open Board
universe u
variable {S : Type u} {P : Patch 6} {x y : Pt} {s t : S} {k : Nat}
variable (A : P.Plan S)
def relevant (s : S) (B W : SetOf Pt) :=
  ∃ k∈(A.left s).E, (A.left s).openAt k W ∧ near B ((A.left s).line k)
def state (s : S) (B W : SetOf Pt) :=
  ¬A.relevant s B W ∨
  ∃ xs t, A.Reach s xs t ∧ (∀ z, B z ↔ z∈xs) ∧ (∀ z, A.W t z ↔ W z ∨ A.W s z)
variable {A} {B W : SetOf Pt} {xs : List Pt}

theorem Reach.noCross (v : A.Reach s xs t) {z : Pt}
    (old : A.B s z) (nw : ¬ A.W s z) : ¬ A.W t z := by
  induction v with
  | start => exact nw
  | step v h ih =>
    obtain ⟨p,_,eq⟩ := A.legal _ _ h
    rw [eq]
    rintro (⟨rfl,_⟩|q)
    · exact p.2.1 ((v.black _).mpr (.inr old))
    exact ih q

theorem current (e : k∈(A.left s).E) (v : A.Reach s xs t)
    (col : ∀ z, A.W t z ↔ W z ∨ A.W s z) (u : (A.left s).openAt k W) :
    P.openAt k (A.W t) := by
  have stale := restE.mp e
  intro z g w
  rcases (col z).mp w with b|b
  · by_cases l : A.B s z
    · -- Any unlogged white stones in the invariant must be ruled out by legality.
      exact v.noCross l (stale.2 z g) w
    exact u z (restLine.mpr ⟨g,l,stale.2 z g⟩) b
  exact stale.2 z g b

/-- At the start of an attack, if an open target may still matter,
    then at most seven moves have been made: two outside, five inside. -/
theorem short (v : A.Reach s xs t) (hi : ∀ z, B z ↔ z∈xs)
    (col : ∀ z, A.W t z ↔ W z ∨ A.W s z) (h : A.relevant s B W) :
    xs.length<8 := by
  obtain ⟨k,e,live,l,n,m⟩ := h
  have c := current e v col live
  obtain ⟨x,y,d,hx,hy,bx,by0⟩ := A.safeTwo _ (restE.mp e).1 c
  have u : x∉xs := fun q => bx ((v.black x).mpr (.inl q))
  have i : y∉xs := fun q => by0 ((v.black y).mpr (.inl q))
  have nd : (x::y::xs).Nodup := List.nodup_cons.mpr
    ⟨by simp [d,u],List.nodup_cons.mpr ⟨i,v.distinct⟩⟩
  have sub : (x::y::xs) ⊆ l ++ (P.w k).seats := by
    intro z g
    apply List.mem_append.mpr
    rcases List.mem_cons.mp g with rfl|r0
    · exact .inr (Window.seat hx.2)
    rcases List.mem_cons.mp r0 with rfl|r1
    · exact .inr (Window.seat hy.2)
    exact (m _ ((hi z).mpr r1)).imp_right (fun a => Window.seat a.2)
  have eq := nd.length_le_of_subset sub
  simp only [List.length_append,List.length_cons,Window.seatsLen] at eq
  omega

def simulation {f g : Pt → Pt} (fc : A.forecast s f g) :
    (A.left s).Protect where
  f := f
  g := g
  inv := A.state s
  empty := .inr ⟨[],s,.start,by simp [blank],by simp [blank]⟩
  safe := by
    intro B W h k e c u
    obtain ⟨xs,t,v,hi,col⟩ := h.resolve_left (fun d => d ⟨k,e,c,u⟩)
    obtain ⟨x,b,n⟩ := A.safe _ _ (restE.mp e).1 (current e v col c)
    have l := mt (v.black x).mpr n
    exact ⟨x,restLine.mpr ⟨b,fun r => l (.inr r),(restE.mp e).2 _ b⟩,
      fun r => l (.inl ((hi x).mp r))⟩
  move := by
    intro B W h x on nb nw
    by_cases small : A.relevant s B W
    case neg =>
      refine ⟨x,on,.inl rfl,nb,.inl ?_⟩
      rintro ⟨k,e,t,l,n,z⟩
      exact small ⟨k,e,fun y m w => t _ m (.inr w),l,n,fun p b => z _ (.inr b)⟩
    obtain ⟨xs,t,v,hi,col⟩ := h.resolve_left (fun d => d small)
    have m : xs.length < 8 := short v hi col small
    have avail0 := restV.mp on
    have avail : A.avail t x :=
      ⟨avail0.1,fun b => ((v.black x).mp b).elim (fun u => nb ((hi x).mpr u)) avail0.2.1,
       fun w => ((col x).mp w).elim nw avail0.2.2⟩
    obtain ⟨re,_,e⟩ := A.legal _ _ avail
    have startFree := v.back (x:=A.reply t x) re
    refine ⟨A.reply t x,restV.mpr startFree,?_,?_,.inr ⟨x::xs,A.next t x,.step v avail,?_,?_⟩⟩
    · by_cases a : A.reply t x=x
      · exact .inl a
      exact .inr ⟨Ne.symm a,fc x _ ⟨xs,t,v,m,avail,rfl,a⟩⟩
    · exact fun r => re.2.1 ((v.black _).mpr (.inl ((hi _).mp r)))
    · intro z;simp only [played,List.mem_cons,hi]
    intro z;rw [e];simp only [added,col,or_assoc]

theorem breach {f g : Pt → Pt} (excess : 15*(A.left s).V.length < 4*(A.left s).E.length) :
    ¬A.forecast s f g := fun h => Nat.not_le_of_lt excess (sixteen (simulation h))

theorem select (excess : 15*(A.left s).V.length < 4*(A.left s).E.length) :
    ∃ x, A.avail s x ∧ A.threeAt s x := by
  apply Classical.byContradiction
  intro low
  obtain ⟨_,_,w⟩ := A.predict s (fun x v h => low ⟨x,v,h⟩)
  exact breach excess w
#print axioms simulation
#print axioms select
end Flex.Grid.Patch.Plan
