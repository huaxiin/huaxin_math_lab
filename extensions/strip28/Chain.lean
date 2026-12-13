import Faces
import HalfLine
open Relay Relay.Mark
namespace StripBook.Higher

def revRow (m i : Nat) := i%4 + 4*(m-1-i/4)
def splitAt (m i : Nat) : Bool × Nat :=
  if i < 4*m then (true,i) else (false,i-4*m)

theorem splitInj (m i j : Nat) (h : splitAt m i = splitAt m j) : i=j := by
  unfold splitAt at *
  split at h <;> split at h <;> simp at h <;> omega

def together (m : Nat) (p q : Board Nat) : Board Nat :=
  fun i => if i < 4*m then p i else q (i-4*m)

/- The six oblique cuts and all vertical cuts exhaust the ordinary
    targets that touch both sides. -/
set_option maxHeartbeats 1800000 in
theorem atBoundary {m n : Nat} (p q : Board Nat)
    (u : bad (tile (m+n)) (together m p q)) :
    bad (tile m) p ∨ bad (tile n) q ∨ crossing (p ∘ revRow m) q := by
  let get (x y : Nat) := together m p q (x+4*y) = black
  have before {x y : Nat} (hx : x < 4) (hy : y < m) (h : get x y) :
      p (x+4*y) = black := by
    simpa only [get,together,ite_eq_left (show x+4*y<4*m by omega)] using h
  have after {x y : Nat} (hy : m ≤ y) (h : get x y) : q (x+4*(y-m)) = black := by
    simpa only [get,together,ite_eq_right (show ¬ x+4*y<4*m by omega),
      show x+4*y-4*m = x+4*(y-m) by omega] using h
  have near {x y : Nat} (hx : x < 4) (hy : y < m) (h : get x y) :
      (p ∘ revRow m) (x+4*(m-1-y)) = black := by
    rw [Function.comp_apply,show revRow m (x+4*(m-1-y)) = x+4*y by unfold revRow;omega]
    exact before hx hy h
  rcases u with ⟨g,hg,h⟩
  simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at hg
  rcases hg with ((⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩) | ⟨x,hx,y,hy,rfl⟩
  · have run (x : Nat) (hx : x < 4) : get x (y) :=
      h _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
    by_cases low : y < m
    · refine .inl ⟨(List.range 4).map (fun x => x+4*(y)),?_,?_⟩
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩))))))
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have b := List.mem_range.mp hx
      exact before b (by omega) (run x b)
    refine .inr (.inl ⟨(List.range 4).map (fun x => x+4*(y-m)),?_,?_⟩)
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by omega),rfl⟩))))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have b := List.mem_range.mp hx
    exact after (by omega) (run x b)
  · have run (x : Nat) (hx : x < 4) : get x (y+x) :=
      h _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
    by_cases low : y+3 < m
    · refine .inl ⟨(List.range 4).map (fun x => x+4*(y+x)),?_,?_⟩
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩))))))
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have b := List.mem_range.mp hx
      exact before b (by omega) (run x b)
    by_cases high : m ≤ y
    · refine .inr (.inl ⟨(List.range 4).map (fun x => x+4*(y-m+x)),?_,?_⟩)
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by omega),rfl⟩))))))
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have b := List.mem_range.mp hx
      rw [show y-m+x = y+x-m by omega]
      exact after (by omega) (run x b)
    right
    right
    have e : m=y+1 ∨ m=y+2 ∨ m=y+3 := by omega
    rcases e with e|e|e
    · refine (.inr (.inl ⟨?_,?_⟩))
      · intro z hz
        simp at hz
        subst z
        simpa [e] using near (by decide) (by omega) (run 0 (by decide))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl
        · simpa [e] using after (by omega) (run 1 (by decide))
        · simpa [e] using after (by omega) (run 2 (by decide))
        · simpa [e] using after (by omega) (run 3 (by decide))
    · refine (.inr (.inr (.inl ⟨?_,?_⟩)))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · simpa [e] using near (by decide) (by omega) (run 1 (by decide))
        · simpa [e] using near (by decide) (by omega) (run 0 (by decide))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · simpa [e] using after (by omega) (run 2 (by decide))
        · simpa [e] using after (by omega) (run 3 (by decide))
    · refine (.inr (.inr (.inr (.inl ⟨?_,?_⟩))))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl
        · simpa [e] using near (by decide) (by omega) (run 2 (by decide))
        · simpa [e] using near (by decide) (by omega) (run 1 (by decide))
        · simpa [e] using near (by decide) (by omega) (run 0 (by decide))
      · intro z hz
        simp at hz
        subst z
        simpa [e] using after (by omega) (run 3 (by decide))
  · have run (x : Nat) (hx : x < 4) : get x (y+3-x) :=
      h _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
    by_cases low : y+3 < m
    · refine .inl ⟨(List.range 4).map (fun x => x+4*(y+3-x)),?_,?_⟩
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩))))
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have b := List.mem_range.mp hx
      exact before b (by omega) (run x b)
    by_cases high : m ≤ y
    · refine .inr (.inl ⟨(List.range 4).map (fun x => x+4*(y-m+3-x)),?_,?_⟩)
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by omega),rfl⟩))))
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have b := List.mem_range.mp hx
      rw [show y-m+3-x = y+3-x-m by omega]
      exact after (by omega) (run x b)
    right
    right
    have e : m=y+1 ∨ m=y+2 ∨ m=y+3 := by omega
    rcases e with e|e|e
    · refine (.inr (.inr (.inr (.inr (.inl ⟨?_,?_⟩)))))
      · intro z hz
        simp at hz
        subst z
        simpa [e] using near (by decide) (by omega) (run 3 (by decide))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl
        · simpa [e] using after (by omega) (run 2 (by decide))
        · simpa [e] using after (by omega) (run 1 (by decide))
        · simpa [e] using after (by omega) (run 0 (by decide))
    · refine (.inr (.inr (.inr (.inr (.inr (.inl ⟨?_,?_⟩))))))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · simpa [e] using near (by decide) (by omega) (run 2 (by decide))
        · simpa [e] using near (by decide) (by omega) (run 3 (by decide))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · simpa [e] using after (by omega) (run 1 (by decide))
        · simpa [e] using after (by omega) (run 0 (by decide))
    · refine (.inr (.inr (.inr (.inr (.inr (.inr ⟨?_,?_⟩))))))
      · intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl
        · simpa [e] using near (by decide) (by omega) (run 1 (by decide))
        · simpa [e] using near (by decide) (by omega) (run 2 (by decide))
        · simpa [e] using near (by decide) (by omega) (run 3 (by decide))
      · intro z hz
        simp at hz
        subst z
        simpa [e] using after (by omega) (run 0 (by decide))
  · have run (i : Nat) (hi : i < 7) : get x (y+i) :=
      h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    by_cases low : y+6 < m
    · refine .inl ⟨(List.range 7).map (fun i => x+4*(y+i)),?_,?_⟩
      · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,
          List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩⟩))
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have t := List.mem_range.mp hi
      exact before hx (by omega) (run i t)
    by_cases high : m ≤ y
    · refine .inr (.inl ⟨(List.range 7).map (fun i => x+4*(y-m+i)),?_,?_⟩)
      · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,
          List.mem_map.mpr ⟨y-m,List.mem_range.mpr (by omega),rfl⟩⟩))
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      rw [show y-m+i=y+i-m by omega]
      exact after (by omega) (run i (List.mem_range.mp hi))
    refine .inr (.inr (.inl ⟨x,hx,m-y,by omega,by omega,?_,?_⟩))
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have t := List.mem_range.mp hi
      have k := near hx (by omega) (run (m-1-y-i) (by omega))
      rwa [show m-1-(y+(m-1-y-i))=i by omega] at k
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have t := List.mem_range.mp hi
    have k := after (by omega) (run (m-y+i) (by omega))
    rwa [show y+(m-y+i)-m=i by omega] at k

theorem Face.involutive {u : Face} (v : u.ok) : u.bar.bar = u := by
  have ha : u.a ≤ 6 := (v 0 (by decide)).2
  have hb : u.b ≤ 6 := (v 1 (by decide)).2
  have hc : u.c ≤ 6 := (v 2 (by decide)).2
  have hd : u.d ≤ 6 := (v 3 (by decide)).2
  simp only [Face.bar,Bool.not_not,show 8-(8-u.a)=u.a by omega,
    show 8-(8-u.b)=u.b by omega,show 8-(8-u.c)=u.c by omega,show 8-(8-u.d)=u.d by omega]

theorem faceInside {u : Face} (v : u.ok) {m : Nat} (h : 6 ≤ m) {g : List Nat}
    (hg : g ∈ face u) {i} (hi : i ∈ g) : i < 4*m := by
  rcases List.mem_append.mp hg with t|d
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp t
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have a := List.mem_range.mp hx
    have b := List.mem_range.mp hj
    have c := v x a
    omega
  have e : g=[1,4] ∨ g=[2,7] ∨ g=[2,5,8] ∨ g=[1,6,11] := by
    split at d <;> split at d <;> simp at d <;> first | exact d | grind
  rcases e with rfl|rfl|rfl|rfl <;> simp at hi <;> omega

/-- A block from u to v guards u at the bottom and the complementary
    profile of v at the top. The reflected board is read from the top. -/
def danger (m : Nat) (u v : Face) (p : Board Nat) :=
  bad (tile m) p ∨ bad (face u) p ∨ bad (face v.bar) (p ∘ revRow m)

structure Link (u v : Face) (m : Nat) : Prop where
  start : u.ok
  stop : v.ok
  size : 6 ≤ m
  win : Defends (danger m u v)

variable {u v w : Face} {m n : Nat}
theorem Link.add (a : Link u v m) (b : Link v w n) : Link u w (m+n) := by
  refine ⟨a.start,b.stop,by have := a.size; omega,?_⟩
  let D : Bool → Region := fun e => if e then danger m u v else danger n v w
  have both : Defends (spread D) := by
    apply simultaneous
    intro e
    cases e
    · exact b.win
    exact a.win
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
  have low : ¬ danger m u v p := fun e => no ⟨true,e⟩
  have high : ¬ danger n v w q := fun e => no ⟨false,e⟩
  rcases H with t | ⟨g,hg,f⟩ | ⟨g,hg,f⟩
  · rcases atBoundary p q t with d|d|d
    · exact low (.inl d)
    · exact high (.inl d)
    have vq : ¬bad (face v.bar.bar) q := by
      rw [Face.involutive a.stop]
      exact fun r => high (.inr (.inl r))
    exact cutSafe (u:=v.bar) (p:=p ∘ revRow m) (fun r => low (.inr (.inr r))) vq d
  · refine low (.inr (.inl ⟨g,hg,?_⟩))
    intro i hi
    simpa only [together,ite_eq_left (faceInside a.start a.size hg hi)] using f i hi
  refine high (.inr (.inr ⟨g,hg,?_⟩))
  intro i hi
  have l := faceInside (Face.barOk b.stop) b.size hg hi
  have first : 4*m ≤ revRow (m+n) i := by unfold revRow;omega
  have second : revRow (m+n) i - 4*m = revRow n i := by unfold revRow;omega
  simpa only [Function.comp_apply,together,ite_eq_right (Nat.not_lt.mpr first),second] using f i hi

theorem Link.ordinary (a : Link u v m) : Wins (tile m) := by
  obtain ⟨I,c⟩ := a.win
  exact ⟨I,c.empty,fun p hp z => c.safe p hp (.inl z),c.play⟩

theorem Link.toEnd (a : Link standard v m) : Wins (actualEnd m) := by
  rw [sameEnd (by have := a.size;omega),← standardFace]
  obtain ⟨I,c⟩ := a.win
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  apply c.safe p hp
  rcases List.mem_append.mp hg with e|e
  · exact .inl ⟨g,e,t⟩
  exact .inr (.inl ⟨g,e,t⟩)

def Path (u v : Face) := ∃ n, Link u v n

theorem Path.trans (a : Path u v) (b : Path v w) : Path u w := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  exact ⟨i+j,a.add b⟩

theorem Path.grow (a : Path u v) (b : Path v v) (k : Nat) : ∃ n ≥ k, Link u v n := by
  obtain ⟨m,r⟩ := b
  induction k with
  | zero =>
    obtain ⟨n,t⟩ := a
    exact ⟨n,Nat.zero_le _,t⟩
  | succ k ih =>
    obtain ⟨n,l,h⟩ := ih
    exact ⟨n+m,by have := r.size;omega,h.add r⟩

theorem cyclePlane (h : Path v v) : PlaneDefense := by
  apply planeFromStrips
  intro k
  obtain ⟨n,l,t⟩ := h.grow h k
  exact ⟨n,l,finish t.ordinary⟩

theorem cycleFromC (a : Path standard v) (b : Path v v) : HalfEnd ∧ PlaneDefense := by
  have big : CofinalEnds := by
    intro k
    obtain ⟨n,l,t⟩ := a.grow b k
    exact ⟨n,l,t.toEnd⟩
  exact ⟨toHalfEnd big,planeFromEnds big⟩

#print axioms Link.add
#print axioms cyclePlane
#print axioms cycleFromC
end StripBook.Higher

