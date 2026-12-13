import Faces
open Relay Relay.Mark
namespace StripBook.Higher.Black

/- A positive certificate for Maker. A child removes Black's chosen
   point and discards all goals containing the White reply. -/
def Clear (p : Board Nat) (F : Family) := ∀ i ∈ F.flatten, p i = free

def Forces (F : Family) : Prop :=
  ∀ I A, Closed A I → ∀ p, I p → Clear p F →
    ∃ q, I q ∧ (∀ i, p i = black → q i = black) ∧ bad F q

theorem forcesLoss {F : Family} (h : Forces F) : ¬ Wins F := by
  rintro ⟨I,c⟩
  obtain ⟨q,hq,_,f⟩ := h _ _ c _ c.empty (fun _ _ => rfl)
  exact c.safe q hq f

theorem tiny {F : Family} {g} (mem : g ∈ F) (s : g.length ≤ 1) : Forces F := by
  intro I A c p hp freeAt
  cases g with
  | nil => exact ⟨p,hp,fun _ v => v,[],mem,by simp [held]⟩
  | cons b r =>
    have e : r=[] := by simpa using s
    subst r
    have bf := freeAt b (List.mem_flatten.mpr ⟨[b],mem,by simp⟩)
    obtain ⟨q,hq,m⟩ := c.play _ hp b bf
    refine ⟨q,hq,m.keep,[b],mem,?_⟩
    intro x hx
    exact (List.mem_singleton.mp hx).symm ▸ m.attack

def others (F : Family) (b : Nat) := (F.flatten.eraseDups).filter (· != b)

theorem next {F : Family} {b : Nat} (hm : b ∈ F.flatten)
    (nw : (others F b).isEmpty = false)
    (step : ∀ w ∈ others F b, Forces (residual F b w)) : Forces F := by
  intro I A c p hp freeAt
  obtain ⟨q,hq,m⟩ := c.play p hp b (freeAt b hm)
  have reply : ∃ w ∈ others F b, ∀ i ∈ F.flatten, New p q i → i=w := by
    by_cases ex : ∃ w ∈ F.flatten, New p q w
    · obtain ⟨w,hw,h⟩ := ex
      have ne : w ≠ b := by
        intro e
        have d := h.2
        rw [e,m.attack] at d
        contradiction
      exact ⟨w,by simp [others,hw,ne],fun i _ k => m.unique i w k h⟩
    have t : ∃ w, w ∈ others F b := by
      cases t : others F b with
      | nil => simp [t] at nw
      | cons a r => exact ⟨a,by simp⟩
    obtain ⟨w,hw⟩ := t
    exact ⟨w,hw,fun i hi h => False.elim (ex ⟨i,hi,h⟩)⟩
  obtain ⟨w,hw,only⟩ := reply
  have clear : Clear q (residual F b w) := by
    intro i hi
    obtain ⟨g,hg,u⟩ := List.mem_flatten.mp hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    simp at he u
    have mem := List.mem_flatten.mpr (show ∃ t ∈ F, i ∈ t from ⟨e,he.1,u.1⟩)
    rcases m.rest i u.2 with k|k
    · exact k.trans (freeAt i mem)
    exact False.elim (he.2 (only i mem k ▸ u.1))
  obtain ⟨r,hr,t,g,hg,held'⟩ := step w hw _ _ c _ hq clear
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
  refine ⟨r,hr,fun i h => t i (m.keep i h),e,(List.mem_filter.mp he).1,?_⟩
  intro i hi
  by_cases k : i=b
  · exact k.symm ▸ t b m.attack
  exact held' i (List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr k⟩)

def pick (data : List Nat) (u : Nat) : Nat :=
  ((data.find? (fun c => c/16 == u)).getD 0)%16

def check (data : List Nat) : Nat → Nat → Family → Bool
  | 0,_,F => F.any fun g => decide (g.length ≤ 1)
  | k+1,u,F =>
      if F.any (fun g => decide (g.length ≤ 1)) then true
      else
        let b := pick data u
        F.flatten.contains b && !(others F b).isEmpty &&
          (others F b).all (fun w => check data k (17*u+w+1) (residual F b w))

theorem mini {F : Family} (h : (F.any (fun g => decide (g.length ≤ 1))) = true) :
    Forces F := by
  obtain ⟨g,hg,u⟩ := List.any_eq_true.mp h
  exact tiny hg (of_decide_eq_true u)

theorem sound {data : List Nat} {k u : Nat} {F : Family}
    (h : check data k u F = true) : Forces F := by
  induction k generalizing F u with
  | zero => exact mini h
  | succ k ih =>
    rw [check] at h
    split at h
    · exact mini (by assumption)
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact next (b:=pick data u) (by simpa using h.1.1) h.1.2 (fun w hw => ih (List.all_eq_true.mp h.2 w hw))

def grid (u : Face) : Family :=
  (tile 4 ++ face u).filter (fun g => g.all fun i => decide (i < 16))

def rawData := readLines (include_str "four.dat")
def decode (row : List Nat) : Face :=
  match row with
  | a::b::c::d::i::_ => ⟨a,b,c,d,i.testBit 0,i.testBit 1⟩
  | _ => standard
def validData (data : List (List Nat)) :=
  data.all (fun r => check (r.drop 5) 8 1 (grid (decode r)))

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
theorem verified : validData rawData = true := by native_decide

theorem lost {r} (h : r ∈ rawData) : ¬ Wins (grid (decode r)) :=
  forcesLoss (sound (List.all_eq_true.mp verified r h))

#print axioms sound
#print axioms lost
end StripBook.Higher.Black

