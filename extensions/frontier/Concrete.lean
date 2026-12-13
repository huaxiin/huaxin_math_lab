import Modes

/- Ordinary alternating play, with the finite mask A of available sites.
   The first argument of Forces says whether the player whose winning
   sets are F moves next. G belongs to that player's opponent. -/
namespace Outside

inductive Forces : Bool → Nat → Goals → Goals → Prop
  | endGame {t A F G} (now : 0 ∈ F) (ok : 0 ∉ G) : Forces t A F G
  | attack {A F G b} (ok : 0 ∉ G) (openB : Nat.testBit A b = true)
      (next : Forces false (dec A b) (playBlack F b) (playWhite G b)) :
      Forces true A F G
  | awaitMove {A F G} (ok : 0 ∉ G) (room : ∃ w, Nat.testBit A w = true)
      (next : ∀ w, Nat.testBit A w = true →
        Forces true (dec A w) (playWhite F w) (playBlack G w)) :
      Forces false A F G

def Fits (F : Goals) (A : Nat) := ∀ e ∈ F, Sub e A

theorem fitsBlack {F : Goals} {A : Nat} (s : Fits F A) (b : Nat) :
    Fits (playBlack F b) (dec A b) := by
  intro e h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact sub_dec (s _ hx) b

theorem fitsWhite {F : Goals} {A : Nat} (s : Fits F A) (w : Nat) :
    Fits (playWhite F w) (dec A w) := by
  intro e h
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  intro i v
  apply (mem_dec _ _ _).mpr
  refine ⟨s e a i v,?_⟩
  rintro rfl
  simp [v] at b

theorem twoMoves {F : Goals} {b w : Nat} (ne : b ≠ w) :
    playWhite (playBlack F b) w = turn F b w := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    have t : (dec e b).testBit w = e.testBit w := by simp [dec,ne]
    unfold playWhite playBlack turn at ih ⊢
    cases u : e.testBit w <;> simp [t,ih,u]

theorem firstReal {F : Goals} {A : Nat} (d : FirstWhite F) (s : Fits F A)
    (room : ∃ w, A.testBit w = true) :
    ∃ w, A.testBit w = true ∧ Safe (playWhite F w) := by
  obtain ⟨w,g⟩ := d
  cases h : A.testBit w with
  | true => exact ⟨w,h,g⟩
  | false =>
    obtain ⟨x,t⟩ := room
    refine ⟨x,t,g.weaken ?_⟩
    intro e he
    have r := (List.mem_filter.mp he).1
    have l : e.testBit w = false := by
      cases z : e.testBit w
      · rfl
      · exact Bool.noConfusion (h.symm.trans (s e r w z))
    exact ⟨e,List.mem_filter.mpr ⟨r,by simp [l]⟩,sub_refl _⟩

theorem noForce {F G : Goals} {A : Nat} {t : Bool} (s : Fits F A)
    (d : if t then Safe F else FirstWhite F) : ¬ Forces t A F G := by
  intro f
  induction f with
  | endGame a ok =>
    split at d
    · exact d.alive a
    · obtain ⟨w,h⟩ := d
      exact h.alive (List.mem_filter.mpr ⟨a,by simp⟩)
  | @attack A F G b ok m r ih =>
    simp only [ite_true] at d
    obtain ⟨w,n,q⟩ := d.step b
    simp only [Bool.false_eq_true,ite_false] at ih
    exact ih (fitsBlack s b) ⟨w,by rw [twoMoves n]; exact q⟩
  | awaitMove ok room next ih =>
    simp only [Bool.false_eq_true,ite_false] at d
    obtain ⟨w,n,q⟩ := firstReal d s room
    exact ih w n (fitsWhite s w) q

def Draw (A : Nat) (F G : Goals) : Prop :=
  ¬ Forces true A F G ∧ ¬ Forces false A G F

def DrawEither (A : Nat) (F G : Goals) : Prop := Draw A F G ∧ Draw A G F

theorem noWinner {F G : Goals} {A : Nat} (f : Fits F A) (g : Fits G A)
    (d : Safe F) (w : Safe G) : DrawEither A F G :=
  ⟨⟨noForce f d, noForce g w.first⟩,⟨noForce g w,noForce f d.first⟩⟩

/-- A robust attack gives Black a reply to every legal White move,
    including moves not on any surviving target. -/
inductive Race : Goals → Goals → Prop
  | final {F G b} (hit : 2^b ∈ F) (ok : 0 ∉ G) : Race F G
  | force {F G b} (useful : On F b) (ok : 0 ∉ G)
      (next : ∀ w, b ≠ w → Race (turn F b w) (turn G w b)) : Race F G

theorem Race.wins {F G : Goals} {A : Nat} (s : Fits F A) (h : Race F G) :
    Forces true A F G := by
  induction h generalizing A with
  | @final F G b hit ok =>
    refine .attack ok (s _ hit b (by simp)) (.endGame ?_ ?_)
    · exact List.mem_map.mpr ⟨_,hit,by simp [dec]⟩
    · exact fun t => ok (List.mem_filter.mp t).1
  | @force F G b useful ok _ ih =>
    obtain ⟨e,r,v⟩ := useful
    refine .attack ok (s e r b v) ?_
    have j : 0 ∉ playWhite G b := fun t => ok (List.mem_filter.mp t).1
    by_cases z : 0 ∈ playBlack F b
    · exact .endGame z j
    · have room : ∃ w, (dec A b).testBit w = true := by
        apply Classical.byContradiction
        intro a
        have d : dec e b = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          cases h : (dec e b).testBit i
          · simp
          · exact False.elim (a ⟨i,sub_dec (s e r) b i h⟩)
        exact z (List.mem_map.mpr ⟨_,r,d⟩)
      refine .awaitMove j room ?_
      intro w hw
      have n := ((mem_dec _ _ _).mp hw).2
      have f := fitsWhite (fitsBlack s b) w
      rw [twoMoves n] at f ⊢
      exact ih w n f

end Outside

