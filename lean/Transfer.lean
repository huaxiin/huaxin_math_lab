import Geometry
import MaskBridge

namespace StripBridge
open SevenUpper StripPair QiziStrip

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem tile_windows_included : Included 11 tileWindows := by
  unfold Included
  decide +kernel

theorem defense_of_stops {k : Nat} (cert : StopsIn 11 k 0 0) : HasDefense tileWin := by
  refine ⟨Invariant 11 tileWindows, ⟨by simp [Separate], Or.inl ⟨k,cert⟩⟩, ?_⟩
  intro M B p inv hp hb
  obtain ⟨safe,q,hq,child⟩ := invariant_step tile_windows_included inv p ⟨hp,hb⟩
  have legal : q ≠ p ∧ q ∉ M := by simpa using hq.1
  exact ⟨safe,q,legal.1,legal.2,hq.2,child⟩

theorem all_strips_of_certificate {k : Nat} (certificate : StopsIn 11 k 0 0) :
    ∀ h : Nat, 1 ≤ h → h ≤ 11 → StrongDraw (@stripWin h) :=
  fun _ pos small => stripResult pos small (defense_of_stops certificate)

theorem relax_depth {h k m b : Nat} :
    StopsIn h k m b → StopsIn h (k+1) m b := by
  induction k generalizing m b with
  | zero => exact fun cover => Or.inl cover
  | succ k ih =>
    rintro (cover | branches)
    · exact Or.inl cover
    · right
      intro p legal
      obtain ⟨safe,q,freeQ,child⟩ := branches p legal
      exact ⟨safe,q,freeQ,ih child⟩

theorem depth_monotone {h k l m b : Nat} (kle : k ≤ l)
    (win : StopsIn h k m b) : StopsIn h l m b := by
  induction kle with
  | refl => exact win
  | step _ ih => exact relax_depth ih

def ExactDepth (h k : Nat) : Prop :=
  StopsIn h k 0 0 ∧ ∀ n, n < k → ¬StopsIn h n 0 0

theorem exact_of_cutoffs {h k : Nat} (up : StopsIn h (k+1) 0 0) (lo : ¬StopsIn h k 0 0) :
    ExactDepth h (k+1) :=
  ⟨up, fun _ hn w => lo (depth_monotone (by omega) w)⟩

end StripBridge
