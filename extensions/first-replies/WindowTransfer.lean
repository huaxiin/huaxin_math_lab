import East
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x y z : Square} {g : List Square}

variable {a b : Int} {G : List Square} {u v : Board Square}

def watches (a b : Int) (i : Square) :=
  ∃ x, region a b x ∧ ∃ d : Dir, coord d x=coord d i

def same (a b : Int) (u q : Board Square) :=
  ∀ i, watches a b i → u i=q i

theorem spot (h : region a b x) : watches a b x := ⟨x,h,.hori,rfl⟩

/-- Simulate an actual move by discarding just the response outside
    the watched lines. -/
theorem imitate (d : same a b u q) (h : region a b x) (k : Turn q x r) :
    ∃ v, Turn u x v ∧ same a b v r := by
  classical
  let v : Board Square := fun i => if watches a b i then r i else u i
  have m : same a b v r := fun i w => by simp [v,w]
  have j (i) (t : New u v i) : New q r i := by
    by_cases l : watches a b i
    · exact ⟨(d _ l).symm.trans t.1,(m _ l).symm.trans t.2⟩
    have := t.2
    simp [v,l,t.1] at this
  refine ⟨v,⟨(d _ (spot h)).trans k.legal,(m _ (spot h)).trans k.attack,?_,?_⟩,m⟩
  · intro i ne
    by_cases l : watches a b i
    · rcases k.rest i ne with w|w
      · exact .inl ((m _ l).trans (w.trans (d _ l).symm))
      exact .inr ⟨(d _ l).trans w.1,(m _ l).trans w.2⟩
    exact .inl (by simp [v,l])
  intro i t w z
  exact k.unique _ _ (j i w) (j t z)

theorem localTwo (d : same a b u q) (t : winTwo a b u) : winTwo a b q := by
  obtain ⟨x,h,f,j⟩ := t
  refine ⟨x,h,(d _ (spot h)).symm.trans f,?_⟩
  intro r k
  obtain ⟨v,l,s⟩ := imitate d h k
  obtain ⟨y,c,m,w⟩ := j _ l
  refine ⟨y,c,(s _ (spot c)).symm.trans m,?_⟩
  intro z t
  obtain ⟨o,a',b'⟩ := imitate s c t
  obtain ⟨g,e,n⟩ := w _ a'
  exact ⟨g,e,fun i r => (b' _ (spot (e.2 _ r))).symm.trans (n i r)⟩

theorem change (d : same a b u q) (s : same a b v r) (h : region a b x)
    (t : departure p pure G u x v) : departure p pure G q x r := by
  refine ⟨t.1,?_,?_⟩
  · intro i k
    rw [←d i ⟨x,h,p.arm x,k⟩]
    exact t.2.1 i k
  intro n
  have l : watches a b (p.tip x) := ⟨x,h,p.arm x,p.inline x⟩
  exact t.2.2 ⟨(d _ l).trans n.1,(s _ l).trans n.2⟩

theorem transfer (d : same a b u q) (c : Challenge p pure a b G n u) :
    Challenge p pure a b G n q := by
  induction c generalizing q with
  | done t => exact .done (localTwo d t)
  | go x h f _ ih =>
    apply Challenge.go x h ((d _ (spot h)).symm.trans f)
    intro r k z
    obtain ⟨v,l,s⟩ := imitate d h k
    exact ih v l (fun j => z (change d s h j)) s

def bounded (q : Board Square) :=
  ∃ m : Int, 0≤m ∧ ∀ i, q i≠free → -m≤i.1 ∧ i.1≤m ∧ -m≤i.2 ∧ i.2≤m

theorem blank (e : bounded q) :
    ∃ a : Int, same a (2*a) (fun _ => free) q := by
  obtain ⟨m,u,k⟩ := e
  refine ⟨2*m+30,?_⟩
  rintro i ⟨z,h,d,v⟩
  apply Eq.symm
  apply Classical.byContradiction
  intro t
  obtain ⟨l,r,a,b⟩ := k _ t
  unfold region at h
  cases d <;> simp only [coord] at v <;> omega

theorem freshFive (e : bounded q) (p : Table) (pure : Bool)
    (ok : allows (fun _ => True) p pure) :
    ∃ a G, Challenge p pure a (2*a) G 5 q := by
  obtain ⟨a,d⟩ := blank e
  obtain ⟨i,_,_,z⟩ := forceFive p a (2*a) pure
    (fun y x _ t _ => ok.2 y x trivial t trivial) [] (by decide)
  exact ⟨a,_,transfer d z⟩

#print axioms freshFive
end Threats.Speed

