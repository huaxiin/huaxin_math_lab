import Std

/- Each point has index 4*(y+6)+x. This file proves statements about
   all short hitting sets of the seam, with no input from the searcher. -/
namespace Seam

abbrev Row := List Nat
abbrev Family := List Row

def targetFamily : Family :=
  ((List.range 3).flatMap fun r =>
    [(List.range 4).map (fun x => 4*(r+3+x)+x),
     (List.range 4).map (fun x => 4*(r+6-x)+x)]) ++
  ((List.range 4).flatMap fun x =>
    (List.range 6).map fun r => (List.range 7).map fun t => 4*(r+t)+x)

def Covers (goals : Family) (w : Row) : Prop :=
  ∀ g ∈ goals, ∃ p ∈ g, p ∈ w

def Contains (patterns : Family) (w : Row) : Prop :=
  ∃ p ∈ patterns, ∀ x ∈ p, x ∈ w

def missed (u e : Row) : Bool := e.all (fun i => !(u.contains i))
def present (p : Family) (u : Row) : Bool :=
  p.any fun f => f.all fun i => u.contains i

def safe (goals bad : Family) (u : Row) : Nat → Bool
  | 0 => present bad u || goals.any (missed u)
  | k+1 => present bad u ||
      match goals.find? (missed u) with
      | none => false
      | some e => e.all (fun i => safe goals bad (i::u) k)

theorem safe_sound (g f : Family) (k : Nat) (u w : Row)
    (hs : safe g f u k = true) (hk : w.length ≤ k)
    (hw : Covers g (w++u)) : Contains f (w++u) := by
  induction k generalizing u w with
  | zero =>
    have h0 : w = [] := by simpa using hk
    subst w
    simp only [List.nil_append] at hw ⊢
    simp only [safe, Bool.or_eq_true] at hs
    rcases hs with hp|hm
    · simpa only [present, List.any_eq_true, List.all_eq_true, List.contains_iff_mem,
        Contains] using hp
    · obtain ⟨e, he, hm⟩ := List.any_eq_true.mp hm
      obtain ⟨i, hi, hui⟩ := hw e he
      have hc := List.all_eq_true.mp hm i hi
      simp [hui] at hc
  | succ k ih =>
    simp only [safe, Bool.or_eq_true] at hs
    rcases hs with hp|hs
    · simp only [present, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at hp
      obtain ⟨e, he, h⟩ := hp
      exact ⟨e, he, fun i hi => List.mem_append_right w (h _ hi)⟩
    · cases h : g.find? (missed u) with
      | none => simp [h] at hs
      | some e =>
        simp only [h] at hs
        have he : e ∈ g := List.mem_of_find?_eq_some h
        have hm : missed u e = true := List.find?_some h
        obtain ⟨i, hi, hu⟩ := hw e he
        have hu' : i ∉ u := by
          have hc := List.all_eq_true.mp hm i hi
          simpa using hc
        have hiw : i ∈ w := (List.mem_append.mp hu).resolve_right hu'
        have len : (w.erase i).length ≤ k := by
          rw [List.length_erase_of_mem hiw]
          omega
        have sub (x : Nat) : x ∈ w++u ↔ x ∈ w.erase i ++ i::u := by
          by_cases hxi : x=i
          · subst x; simp [hiw]
          · simp [List.mem_erase_of_ne hxi, hxi]
        have cov : Covers g (w.erase i ++ i::u) := by
          intro a ha
          obtain ⟨x,hx,hwx⟩ := hw a ha
          exact ⟨x,hx,(sub x).mp hwx⟩
        obtain ⟨a,ha,hp⟩ := ih _ _ (List.all_eq_true.mp hs _ hi) len cov
        exact ⟨a,ha,fun x hx => (sub x).mpr (hp x hx)⟩

def ring : Family := (List.range 8).map fun i =>
  (List.range 4).map fun k => 20+(i+k)%8

def single : Family :=
  [[21],[17,19],[16,23],[22,24],[25,26],[18,27],[20,31],[15,32]]

def two : Family :=
  [[21],[25],[15,20,22,29,31],[19,24,26,17,35]]

def three : Family :=
  [[20],[21],[25],[24,26],[22,23],[27,30],[29,31],[16,35],[17,28],[12,15]]

def statement (p : Family) (k : Nat) : Prop :=
  ∀ w : Row, w.length ≤ k → Covers targetFamily w → Contains p w

theorem reduce (p : Family) (k : Nat) (h : safe targetFamily p [] k) : statement p k := by
  intro w len cov
  simpa using safe_sound targetFamily p k [] w h len (by simpa using cov)
end Seam

