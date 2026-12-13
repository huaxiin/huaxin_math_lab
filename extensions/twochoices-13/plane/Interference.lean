import Loans
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat} {x y z : X}
variable (r : Rule T)

def catches (T : Board X) (k : Nat) (x y z : X) :=
  ∀ S, T.Ring k S → S x ∨ S y ∨ S z

theorem orderImpossible (a : T.loan k x) (b : T.loan k y) (v : T.loan k z)
    (n : x≠y) (p : x≠z) (q : y≠z) (c : T.catches k x y z)
    (i : ¬interferes r k x y) (l : ¬interferes r k x z) (j : ¬interferes r k y z) : False := by
  obtain ⟨S,g,u,d,f⟩ := three r a b v n p q i l j
  exact f (((c S g).resolve_left u).resolve_left d)

theorem spin (a : T.loan k x) (b : T.loan k y) (v : T.loan k z)
    (n : x≠y) (p : x≠z) (q : y≠z) (c : T.catches k x y z) :
    (interferes r k x y ∧ interferes r k y z ∧ interferes r k z x) ∨
    (interferes r k y x ∧ interferes r k z y ∧ interferes r k x z) := by
  have xy := noBoth r a b n
  have yz := noBoth r b v q
  have zx := noBoth r v a p.symm
  have u := orderImpossible r a b v n p q c
  have w := orderImpossible r b a v n.symm q p (by intro S g;have := c S g;grind only)
  have t := orderImpossible r a v b p n q.symm (fun S g => (c S g).imp_right Or.symm)
  have h := orderImpossible r b v a q n.symm p.symm (by intro S g;have := c S g;grind only)
  have m := orderImpossible r v a b p.symm q.symm n (by intro S g;have := c S g;grind only)
  have e := orderImpossible r v b a q.symm p.symm n.symm (by intro S g;have := c S g;grind only)
  by_cases s : interferes r k x y
  · have syz : interferes r k y z := by
      apply Classical.byContradiction;intro neg
      by_cases xz : interferes r k x z
      · exact h neg (xy s) (fun i => zx i xz)
      exact w (xy s) neg xz
    exact .inl ⟨s,syz,Classical.byContradiction fun neg => e (yz syz) neg (xy s)⟩
  have sr : interferes r k x z := by
    apply Classical.byContradiction;intro neg
    have y0 := Classical.byContradiction (fun y0 => u s neg y0)
    exact t neg s (yz y0)
  have s1 : interferes r k z y := Classical.byContradiction (fun j => m (fun i => zx i sr) j s)
  exact .inr ⟨Classical.byContradiction fun j => h (fun i => yz i s1) j (fun i => zx i sr),s1,sr⟩

/-- If every transversal meets every surviving cycle then the
    interference directions are constant between the first two pairs. -/
theorem uniform {A B : X → Prop} (a : ∀ x, A x → T.loan k x)
    (b : ∀ y, B y → T.loan k y) (v : T.loan k z)
    (n : ∀ x y, A x → B y → x≠y) (p : ¬ A z) (q : ¬ B z)
    (c : ∀ x y, A x → B y → T.catches k x y z)
    (s : A x) (t : B y) (h : interferes r k x y) :
    ∀ i j, A i → B j → interferes r k i j := by
  have turn (i j) (l : A i) (m : B j) :=
    spin r (a i l) (b j m) v (n i j l m)
      (fun d => p (d ▸ l)) (fun d => q (d ▸ m)) (c i j l m)
  have u := (turn x y s t).resolve_right (fun d => noBoth r (a x s) (b y t) (n x y s t) h d.1)
  intro i j l m
  have e := (turn i y l t).resolve_right
    (fun d => noBoth r (b y t) v (fun w => q (w ▸ t)) u.2.1 d.2.1)
  exact ((turn i j l m).resolve_right
    (fun d => noBoth r v (a i l) (fun w => p (w.symm ▸ l)) e.2.2 d.2.2)).1

theorem cliqueImpossible {a b c d : X} (i : T.loan k a) (j : T.loan k b)
    (u : T.loan k c) (v : T.loan k d) (m : a≠b) (n : c≠d)
    (p : interferes r k a c) (q : interferes r k a d)
    (z : interferes r k b c) (w : interferes r k b d) : False :=
  elsewhere u v n (T.linear p z q w (different r i j m))

include r in
theorem noTransversal {A B : X → Prop} (a : ∀ x, A x → T.loan k x)
    (b : ∀ y, B y → T.loan k y) (v : T.loan k z)
    (n : ∀ x y, A x → B y → x≠y) (p : ¬ A z) (q : ¬ B z)
    (c : ∀ x y, A x → B y → T.catches k x y z)
    (l : ∃ i j, i≠j ∧ A i ∧ A j) (m : ∃ i j, i≠j ∧ B i ∧ B j) : False := by
  obtain ⟨i,j,d,x,y⟩ := l
  obtain ⟨s,t,e,g,h⟩ := m
  have ct := spin r (a _ x) (b _ g) v (n _ _ x g)
    (fun l => p (l ▸ x)) (fun l => q (l ▸ g)) (c _ _ x g)
  rcases ct with w|w
  · have u := uniform r a b v n p q c x g w.1
    exact cliqueImpossible r (a _ x) (a _ y) (b _ g) (b _ h) d e
      (u _ _ x g) (u _ _ x h) (u _ _ y g) (u _ _ y h)
  have b' : ∀ s t, B s → A t → T.catches k s t z := by
    intro m n f l R y
    have o := c _ _ l f R y
    grind only
  have u := uniform r b a v (fun _ _ l m => (n _ _ m l).symm) q p b' g x w.1
  exact cliqueImpossible r (b _ g) (b _ h) (a _ x) (a _ y) e d
    (u _ _ g x) (u _ _ g y) (u _ _ h x) (u _ _ h y)
#print axioms noTransversal
end Flex.Board
