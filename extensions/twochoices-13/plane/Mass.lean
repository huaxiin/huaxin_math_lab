import Spokes
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat}
variable {A B C D : X → Prop} {x y z : X}

def localUnit (T : Board X) (k : Nat) (A : X → Prop) (x : X) :=
  if A x then T.units k x else 0
def mass (T : Board X) (k : Nat) (A : X → Prop) :=
  total T.V (T.localUnit k A)

theorem oneSet (a : A x) : T.localUnit k A x = T.units k x := by simp [localUnit,a]

theorem merged (T : Board X) (k : Nat) (a : disj A B) :
    T.mass k A + T.mass k B = T.mass k (fun x => A x ∨ B x) := by
  unfold mass
  rw [←join]
  have eq : (fun x => T.localUnit k A x + T.localUnit k B x) =
      T.localUnit k (fun x => A x ∨ B x) := by
    funext x
    by_cases b : A x
    · simp [localUnit,b,a x b]
    simp [localUnit,b]
  rw [eq]
theorem massBound (T : Board X) (k : Nat) (A : X → Prop) : T.mass k A ≤ T.q k := by
  apply monotone
  intro x _
  unfold localUnit
  split <;> omega

theorem disj.symm (a : disj A B) : disj B A := fun x b c => a x c b
theorem disj.or (a : disj A C) (b : disj B C) : disj (fun x => A x ∨ B x) C :=
  fun x h => h.elim (a x) (b x)
theorem massThree (T : Board X) (k : Nat) (ab : disj A B) (ac : disj A C) (bc : disj B C) :
    T.mass k A + T.mass k B + T.mass k C ≤ T.q k := by
  rw [merged T k ab,merged T k (ac.or bc)]
  exact massBound _ _ _
theorem massFour (T : Board X) (k : Nat) (ab : disj A B) (ac : disj A C) (bc : disj B C)
    (ad : disj A D) (bd : disj B D) (cd : disj C D) :
    T.mass k A + T.mass k B + T.mass k C + T.mass k D ≤ T.q k := by
  rw [merged T k ab]
  exact massThree T k (ac.or bc) (ad.or bd) cd

theorem insideTwo (a : T.Ring k A) (g : A x) (h : A y) (d : x≠y) :
    T.units k x + T.units k y ≤ T.mass k A := by
  have on : ∀ z∈[x,y], z∈T.V := by simp [T.inside (a.on x g),T.inside (a.on y h)]
  have n := few (show [x,y].Nodup by simp [d]) (b:=T.V) (fun {z} v => on _ v) (T.localUnit k A)
  simpa [mass,oneSet g,oneSet h] using n

theorem massTwo (a : T.Ring k A) : 2 ≤ T.mass k A := by
  obtain ⟨x,y,d,g,h⟩ := T.two a
  have i := insideTwo a g h d
  have l := contributes (show T.active k x from ⟨A,a,g⟩)
  have m := contributes (show T.active k y from ⟨A,a,h⟩)
  omega

theorem massPure (a : T.Ring k A) (u : T.mass k A≤2) : ∀ x, A x → T.loan k x := by
  intro x g
  obtain ⟨y,h,p⟩ := a.next _ g
  have i := insideTwo a g h p.1
  have l := contributes (show T.active k x from ⟨A,a,g⟩)
  have m := contributes (show T.active k y from ⟨A,a,h⟩)
  exact floorQ ⟨A,a,g⟩ (by omega)

theorem massClean (a : T.Ring k A) (u : ∀ x, A x → ¬T.loan k x) : 4 ≤ T.mass k A := by
  obtain ⟨x,y,d,g,h⟩ := T.two a
  have i := insideTwo a g h d
  have l := oneOrMore (show T.active k x from ⟨A,a,g⟩) (u _ g)
  have m := oneOrMore (show T.active k y from ⟨A,a,h⟩) (u _ h)
  omega

theorem massDuo (a : T.Ring k A) (u : ∀ x, A x → ¬T.loan k x) (l : T.mass k A≤5)
    (g : A x) (h : A y) (d : x≠y) : T.duo k x y := by
  apply duoOf a d
  intro z v
  apply Classical.byContradiction
  intro e
  have dx : z≠x := fun s => e (.inl s)
  have dy : z≠y := fun s => e (.inr s)
  have on : ∀ p∈[z,x,y], p∈T.V := by
    simp [T.inside (a.on x g),T.inside (a.on y h),T.inside (a.on z v)]
  have n := few (show [z,x,y].Nodup by simp [d,dx,dy]) (b:=T.V) (fun {p} w => on _ w)
    (T.localUnit k A)
  simp only [t1,t0,oneSet g,oneSet h,oneSet v] at n
  have c := oneOrMore (show T.active k x from ⟨A,a,g⟩) (u _ g)
  have m := oneOrMore (show T.active k y from ⟨A,a,h⟩) (u _ h)
  have p := oneOrMore (show T.active k z from ⟨A,a,v⟩) (u _ v)
  unfold mass at l
  omega

#print axioms massPure
#print axioms massDuo
end Flex.Board
