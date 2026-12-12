import Filter
open Relay Relay.Mark
namespace StripBook.Higher

def rev (n i : Nat) := if i < 4*n then revRow n i else i
def lr (i : Nat) := 3-i%4+4*(i/4)

theorem revInj (n i j : Nat) (h : rev n i = rev n j) : i=j := by
  unfold rev revRow at h
  split at h <;> split at h <;> omega
theorem lrInj (i j : Nat) (h : lr i = lr j) : i=j := by
  unfold lr at h
  omega

theorem flipVertical {n : Nat} {p : Board Nat} (b : bad (tile n) (p ∘ rev n)) :
    bad (tile n) p := by
  obtain ⟨g,hg,r⟩ := b
  have apply (x y) (hx : x<4) (hy : y<n) (mem : x+4*y ∈ g) :
      p (x+4*(n-1-y))=black := by
    have e : rev n (x+4*y) = x+4*(n-1-y) := by unfold rev revRow; split <;> omega
    simpa only [Function.comp_apply,e] using r _ mem
  simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at hg
  rcases hg with ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩
  · refine ⟨(List.range 4).map (fun x => x + 4*(n-1-y)),?_,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨n-1-y,List.mem_range.mpr (by omega),rfl⟩))))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hx
    have v := apply x (y) h (by omega) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rwa [show n-1-(y)=n-1-y by omega] at v
  · refine ⟨(List.range 4).map (fun x => x + 4*(n-4-y+3-x)),?_,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨n-4-y,List.mem_range.mpr (by omega),rfl⟩))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hx
    have v := apply x (y+x) h (by omega) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rwa [show n-1-(y+x)=n-4-y+3-x by omega] at v
  · refine ⟨(List.range 4).map (fun x => x + 4*(n-4-y+x)),?_,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨n-4-y,List.mem_range.mpr (by omega),rfl⟩))))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hx
    have v := apply x (y+3-x) h (by omega) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rwa [show n-1-(y+3-x)=n-4-y+x by omega] at v
  · refine ⟨(List.range 7).map (fun i => x+4*(n-7-y+i)),?_,?_⟩
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨n-7-y,List.mem_range.mpr (by omega),rfl⟩⟩))
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hj
    have v := apply x (y+(6-j)) hx (by omega) (List.mem_map.mpr ⟨6-j,List.mem_range.mpr (by omega),rfl⟩)
    rwa [show n-1-(y+(6-j))=n-7-y+j by omega] at v

theorem flipHorizontal {n : Nat} {p : Board Nat} (b : bad (tile n) (p ∘ lr)) :
    bad (tile n) p := by
  obtain ⟨g,hg,r⟩ := b
  have apply (x y) (hx : x<4) (mem : x+4*y ∈ g) :
      p (3-x+4*y)=black := by
    have e : lr (x+4*y) = 3-x+4*y := by unfold lr;omega
    simpa only [Function.comp_apply,e] using r _ mem
  simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at hg
  rcases hg with ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩
  · refine ⟨(List.range 4).map (fun x => x + 4*(y)),?_,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩))))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hx
    have v := apply (3-x) (y) (by omega) (List.mem_map.mpr ⟨3-x,List.mem_range.mpr (by omega),rfl⟩)
    rwa [show 3-(3-x)=x by omega] at v
  · refine ⟨(List.range 4).map (fun x => x + 4*(y+3-x)),?_,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hx
    have v := apply (3-x) (y+(3-x)) (by omega) (List.mem_map.mpr ⟨3-x,List.mem_range.mpr (by omega),rfl⟩)
    rwa [show 3-(3-x)=x by omega,show y+(3-x)=y+3-x by omega] at v
  · refine ⟨(List.range 4).map (fun x => x + 4*(y+x)),?_,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩))))))
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hx
    have v := apply (3-x) (y+3-(3-x)) (by omega) (List.mem_map.mpr ⟨3-x,List.mem_range.mpr (by omega),rfl⟩)
    rwa [show 3-(3-x)=x by omega,show y+3-(3-x)=y+x by omega] at v
  · refine ⟨(List.range 7).map (fun i => (3-x)+4*(y+i)),?_,?_⟩
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨3-x,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩⟩))
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have h := List.mem_range.mp hj
    exact apply x (y+j) hx (List.mem_map.mpr ⟨j,hj,rfl⟩)

theorem Face.atMirror (u : Face) {x : Nat} (hx : x<4) :
    u.mirror.height x = u.height (3-x) := by
  have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> rfl
theorem Face.mirrorOk {u : Face} (v : u.ok) : u.mirror.ok := by
  intro x hx
  rw [Face.atMirror _ hx]
  exact v _ (by omega)
theorem flipFace {u : Face} {p : Board Nat} (h : bad (face u.mirror) (p ∘ lr)) :
    bad (face u) p := by
  rw [faceBad] at h ⊢
  rcases h with ⟨x,hx,w⟩|⟨c,w⟩|⟨c,w⟩|w|w
  · refine .inl ⟨3-x,by omega,?_⟩
    rw [Face.atMirror u hx] at w
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have v := w _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    rwa [Function.comp_apply,show lr (x+4*j) = 3-x+4*j by unfold lr;omega] at v
  · refine .inr (.inr (.inl ⟨c,?_⟩))
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact w 1 (by decide)
    exact w 4 (by decide)
  · refine .inr (.inl ⟨c,?_⟩)
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact w 2 (by decide)
    exact w 7 (by decide)
  · refine .inr (.inr (.inr (.inr ?_)))
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact w 2 (by decide)
    · exact w 5 (by decide)
    exact w 8 (by decide)
  refine .inr (.inr (.inr (.inl ?_)))
  intro i hi
  simp at hi
  rcases hi with rfl|rfl|rfl
  · exact w 1 (by decide)
  · exact w 6 (by decide)
  exact w 11 (by decide)

variable {m : Nat} {u v : Face}

theorem Link.reverse (a : Link u v m) : Link v.bar u.bar m := by
  refine ⟨Face.barOk a.stop,Face.barOk a.start,a.size,?_⟩
  refine restrict (rev m) (revInj m) ?_ a.win
  intro p z
  rcases z with t|⟨g,hg,r⟩|z
  · exact .inl (flipVertical t)
  · refine .inr (.inr ⟨g,hg,?_⟩)
    intro i hi
    simpa only [Function.comp_apply,rev,ite_eq_left (faceInside (Face.barOk a.stop) a.size hg hi)]
      using r i hi
  rw [Face.involutive a.start] at z
  obtain ⟨g,hg,r⟩ := z
  refine .inr (.inl ⟨g,hg,?_⟩)
  intro i hi
  have x := faceInside a.start a.size hg hi
  have e : rev m (revRow m i) = i := by
    unfold rev revRow
    split <;> omega
  simpa only [Function.comp_apply,e] using r i hi

theorem Link.mirror (a : Link u v m) : Link u.mirror v.mirror m := by
  refine ⟨Face.mirrorOk a.start,Face.mirrorOk a.stop,a.size,?_⟩
  refine restrict lr lrInj ?_ a.win
  intro p z
  rcases z with t|b|h
  · exact .inl (flipHorizontal t)
  · exact .inr (.inl (flipFace b))
  have e : (p ∘ lr) ∘ revRow m = (p ∘ revRow m) ∘ lr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    unfold lr revRow
    omega
  rw [e] at h
  exact .inr (.inr (flipFace h))

theorem Path.reverse (a : Path u v) : Path v.bar u.bar := by
  obtain ⟨m,k⟩ := a
  exact ⟨m,k.reverse⟩
theorem Path.mirror (a : Path u v) : Path u.mirror v.mirror := by
  obtain ⟨m,k⟩ := a
  exact ⟨m,k.mirror⟩

#print axioms Link.reverse
#print axioms Link.mirror
end StripBook.Higher

