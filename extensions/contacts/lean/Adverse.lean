module
public import Targets
public import Black
meta import Black
meta import Targets
@[expose] public section

namespace Contacts

/-- Parse the finite lists of excluded profiles. They are hints: separate
theorems check coverage and that every hinted profile really loses. -/
def parseRows (s : String) : List Row :=
  ((s.splitOn "\n").map fun l =>
    ((l.toList.filter Char.isDigit).map fun c => c.toNat - 48)).filter (·.length == 8)
def mirror (a : Row) := a.drop 4 ++ a.take 4
def preRows : List Row :=
  ((parseRows (include_str "../cap8.txt")).filter (fun r => r.all (· ≤ 4))).flatMap
    fun r => [r,mirror r]
def capRows := parseRows (include_str "../dyncap-soft.txt")
def tagRows := parseRows (include_str "../pairblind.txt")

namespace Black
def allCheck (d : ByteArray) : List Game → Nat → Bool
  | [], k => k == d.size
  | g::gs, k =>
    let (n,k) := num d k
    let (base,k) := collect d n k []
    let (m,k) := num d k
    -- Recover the cursor with a tail-recursive scan of packet lengths.
    let rec skip : Nat → Nat → Nat
      | 0, p => p
      | t+1, p =>
        let (_,p) := num d p
        let (_,p) := num d p
        let (_,p) := num d p
        let (q,p) := num d p
        skip t (collect d q p []).2
    let r := play d base m k #[]
    fits g r.1 && allCheck d gs (skip m k)

theorem allCheck_sound {d l k} (ok : allCheck d l k = true) :
    ∀ g ∈ l, ¬ Safe g := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [allCheck] at ok
    dsimp only at ok
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp ok
    intro g hg
    rcases List.mem_cons.mp hg with h|h
    · subst g
      intro s
      exact (play_sound (by simp [Invariant])) (safe_mono (fits_iff.mp ha) s _)
    · exact ih hl g h

end Black
def beforeData := (include_str "pre.dat").toUTF8
def capData := (include_str "cap.dat").toUTF8
def tagData := (include_str "blind.dat").toUTF8
def fourData := (include_str "no.dat").toUTF8

theorem before_attacks : ∀ r ∈ preRows, ¬ Safe (named r) := by
  have h : Black.allCheck beforeData (boards preRows named) 0 = true := by native_decide
  exact fun r hr => Black.allCheck_sound h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem cap_attacks : ∀ r ∈ capRows, ¬ Safe (forced4 r) := by
  have h : Black.allCheck capData (fourBoards capRows) 0 = true := by native_decide
  have small : fits core softer = true := by decide +kernel
  intro r hr s
  apply Black.allCheck_sound h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  apply safe_mono _ s
  apply refW; apply refB
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨f,hf,q⟩ := fits_iff.mp small e he
    exact ⟨f,List.mem_append_left _ hf,q⟩
  · exact ⟨e,List.mem_append_right _ he,sub_refl _⟩

theorem tag_attacks : ∀ r ∈ tagRows, ¬ Safe (afterTag r) := by
  have h : Black.allCheck tagData (boards tagRows afterTag) 0 = true := by native_decide
  exact fun r hr => Black.allCheck_sound h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem internal_attacks : ∀ b ∈ exceptions, ∀ a ∈ smallBad, ¬ Safe (forbidden b a) := by
  have h : Black.allCheck fourData noBoards 0 = true := by native_decide
  intro b hb a ha
  exact Black.allCheck_sound h _ (List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)

#print axioms before_attacks
#print axioms cap_attacks
#print axioms tag_attacks
#print axioms internal_attacks
end Contacts
