module
public import Black

meta import Black
@[expose] public section

/-! A concrete 24-row obstruction, quantified over all White replies.
This is the strengthened four-column task, not ordinary seven-in-a-row. -/
namespace Contacts

def wingData := (include_str "band24.dat").toUTF8

theorem target_count : (band 24).length = 150 := by decide +kernel

theorem band24 : Attack 18 (band 24) := by
  apply Black.check_sound (d := wingData) (base := band 24)
  native_decide

theorem no_band_defence : ¬ Safe (band 24) := fun s => band24 (s 18)

/-- Adding goals or replacing them by still shorter ones cannot repair the counterexample. -/
theorem no_extension {g : Game} (h : Refines g (band 24)) : Attack 18 g :=
  fun s => band24 (hold_mono h s)

#print axioms target_count
#print axioms band24
#print axioms no_extension
end Contacts
