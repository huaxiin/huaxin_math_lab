import Heights
import Attack
open Relay Relay.Mark
namespace StripBook.Higher

def revRow (m i : Nat) := i%4 + 4*(m-1-i/4)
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

def easier (F G : Family) :=
  F.all fun g => G.any fun u => u.all fun i => g.contains i
theorem relax {F G : Family} (h : easier F G = true) (w : Wins G) : Wins F := by
  obtain ⟨I,c⟩ := w
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  obtain ⟨u,hu,k⟩ := List.any_eq_true.mp (List.all_eq_true.mp h g hg)
  exact c.safe p hp ⟨u,hu,fun i hi => t i (by simpa using List.all_eq_true.mp k i hi)⟩

namespace Thin


/-- A seven can meet both outer blocks when the middle has fewer
    than six rows. The first six rows are numbered in increasing physical
    order. Both outside fragments are then read from the nearest seam. -/
def left (g : List Nat) := (g.filter fun i => decide (i < 24)).map (revRow 6)
def right (m : Nat) (g : List Nat) :=
  (g.filter fun i => decide (4*(6+m) ≤ i)).map (fun i => i-4*(6+m))
def inside (m : Nat) (g : List Nat) :=
  (g.filter fun i => decide (24 ≤ i ∧ i < 4*(6+m))).map (fun i => i-24)
end Thin
end StripBook.Higher

