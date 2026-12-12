import Tight
open Relay Relay.Mark
namespace StripBook.Higher

def outer : Face := ⟨4,5,5,4,true,true⟩
def middle : Face := ⟨4,3,3,4,false,false⟩
def W (m : Nat) := Wins (tile m ++ face outer)
theorem outerOK : outer.ok := by
  intro x hx
  have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> decide

def whiteTables := readLines (include_str "fourWhite.dat")
def whiteTarget := (parse (whiteTables.reverse.headD [])).1
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
theorem whiteValid : valid whiteTarget [] whiteTables = true := by native_decide
theorem coversMiddle : easier (doubleGoals 4 middle middle) whiteTarget = true := by native_decide

/-- No external game assumption is used to certify the middle layer. -/
theorem bridge : Wins (doubleGoals 4 middle middle) :=
  relax coversMiddle (sound whiteValid (by simp [All]))

def lowD (m : Nat) (u : Face) (p : Board Nat) :=
  bad (tile m) p ∨ bad (face u) (p ∘ revRow m)

theorem lowFlip {u : Face} {m : Nat} (hi : 6 ≤ m) (ok : u.ok)
    (x : Wins (tile m ++ face u)) : Defends (lowD m u) := by
  refine restrict (rev m) (revInj m) ?_ x
  intro p z
  rcases z with r|⟨g,hg,k⟩
  · obtain ⟨g,hg,w⟩ := flipVertical r
    exact ⟨g,List.mem_append.mpr (.inl hg),w⟩
  refine ⟨g,List.mem_append.mpr (.inr hg),?_⟩
  intro i hi'
  have l := faceInside ok hi hg hi'
  have e : rev m (revRow m i) = i := by unfold rev revRow; split <;> omega
  simpa only [Function.comp_apply,e] using k i hi'

theorem joinWith {u : Face} {m n : Nat} {F : Family}
    (fits : ∀ g ∈ F, ∀ i ∈ g, i < 4*m)
    (a : Defends (fun p => lowD m u p ∨ bad F p))
    (b : Wins (tile n ++ face u.bar)) : Wins (tile (m+n) ++ F) := by
  let D : Bool → Region := fun e =>
    if e then (fun p => lowD m u p ∨ bad F p) else bad (tile n ++ face u.bar)
  have both : Defends (spread D) := by
    apply simultaneous
    intro e
    cases e
    · exact b
    exact a
  refine restrict (splitAt m) (splitInj m) ?_ both
  intro z H
  let p : Board Nat := fun i => z (true,i)
  let q : Board Nat := fun i => z (false,i)
  have eq : z ∘ splitAt m = together m p q := by
    funext i
    unfold Function.comp splitAt together
    split <;> rfl
  rw [eq] at H
  apply Classical.byContradiction
  intro no
  have low : ¬ (lowD m u p ∨ bad F p) := fun e => no ⟨true,e⟩
  have high : ¬ bad (tile n ++ face u.bar) q := fun e => no ⟨false,e⟩
  obtain ⟨g,hg,r⟩ := H
  rcases List.mem_append.mp hg with t|f
  · rcases atBoundary (n:=n) p q ⟨g,t,r⟩ with d|⟨e,he,v⟩|d
    · exact low (.inl (.inl d))
    · exact high ⟨e,List.mem_append.mpr (.inl he),v⟩
    have vq : ¬bad (face u.bar) q := by
      rintro ⟨e,he,v⟩
      exact high ⟨e,List.mem_append.mpr (.inr he),v⟩
    exact cutSafe (u:=u) (p:=p ∘ revRow m) (fun l => low (.inl (.inr l))) vq d
  refine low (.inr ⟨g,f,?_⟩)
  intro i hi
  simpa only [together,ite_eq_left (fits g f i hi)] using r i hi

theorem addMiddle {n : Nat} (b : W n) : Wins (tile (4+n) ++ face middle) := by
  apply joinWith (u:=middle) _ _ b
  · have h : (face middle).all (fun g => g.all fun i => decide (i<4*4)) = true := by decide
    exact fun g hg i hi => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) i hi)
  obtain ⟨I,c⟩ := bridge
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ((⟨g,hg,t⟩ | ⟨g,hg,t⟩) | ⟨g,hg,t⟩)
  · exact c.safe p hp ⟨g,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hg))),t⟩
  · apply c.safe p hp
    refine ⟨g.map (revRow 4),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,hg,rfl⟩)),?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact t j hj
  exact c.safe p hp ⟨g,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hg))),t⟩

theorem bridgeTile {m n : Nat} (h : 6 ≤ m) (a : W m) (b : W n) : Wins (tile (m+4+n)) := by
  have l : Defends (fun p => lowD m outer p ∨ bad [] p) := by
    obtain ⟨I,c⟩ := lowFlip h outerOK a
    refine ⟨I,c.empty,?_,c.play⟩
    rintro p hp (k|⟨_,mem,_⟩)
    · exact c.safe p hp k
    contradiction
  have t := joinWith (F:=[]) (m:=m) (n:=4+n) (u:=outer) (by simp) l (addMiddle b)
  simpa [Nat.add_assoc] using t

theorem bridgeStrip {m n h : Nat} (l : 6 ≤ m) (a : W m) (b : W n) (size : h ≤ m+4+n) :
    RealDefense h := finish (down size (bridgeTile l a b))

theorem thirty (a : W 13) : RealDefense 30 := bridgeStrip (m:=13) (n:=13) (by decide) a a (by decide)

#print axioms bridge
#print axioms bridgeStrip
#print axioms thirty
end StripBook.Higher

