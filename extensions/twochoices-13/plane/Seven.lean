import Mass
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat}
variable {A B C : X → Prop} {x y z : X}
variable (r : Rule T)

include r in
theorem noTwoPure (h : T.q k≤7) (s : ∀ x, T.active k x → T.splitAt k x)
    (a : T.Ring k A) (b : T.Ring k B) (c : T.Ring k C)
    (ab : disj A B) (ac : disj A C) (bc : disj B C)
    (w : T.mass k A≤2) (v : T.mass k B≤2) (e : C z) (u : T.loan k z) : False := by
  apply noTransversal r (massPure a w) (massPure b v) u (fun _ _ => ab.ne)
    (fun m => ac z m e) (fun m => bc z m e) _ (T.two a) (T.two b)
  intro i j g l S f
  by_cases si : S i
  · exact .inl si
  by_cases sj : S j
  · exact .inr (.inl sj)
  by_cases sz : S z
  · exact .inr (.inr sz)
  have bd := massFour T k ab ac bc (T.separate a f s g si) (T.separate b f s l sj)
    (T.separate c f s e sz)
  have := massTwo a
  have := massTwo b
  have := massTwo c
  have := massTwo f
  omega

include r in
theorem allLoans (h : T.q k≤7) (s : ∀ x, T.active k x → T.splitAt k x)
    (a : T.Ring k A) (b : T.Ring k B) (c : T.Ring k C)
    (ab : disj A B) (ac : disj A C) (bc : disj B C)
    (give : ∀ S, T.Ring k S → ∃ x, S x ∧ T.loan k x) : False := by
  have e := massThree T k ab ac bc
  have w := massTwo a
  have v := massTwo b
  have u := massTwo c
  by_cases ma : 2<T.mass k A
  · obtain ⟨_,z,q⟩ := give A a
    exact noTwoPure r h s b c a bc ab.symm ac.symm (by omega) (by omega) z q
  by_cases mb : 2<T.mass k B
  · obtain ⟨_,z,q⟩ := give B b
    exact noTwoPure r h s a c b ac ab bc.symm (by omega) (by omega) z q
  obtain ⟨_,z,q⟩ := give C c
  exact noTwoPure r h s a b c ab ac bc (by omega) (by omega) z q

include r in
theorem clean7 (h : T.q k ≤ 7) (e : k∈T.E)
    (s : ∀ x, T.active k x → T.splitAt k x) :
    ∃ S, T.Ring k S ∧ ∀ x, S x → ¬T.loan k x := by
  apply Classical.byContradiction
  intro no
  have point (A) (a : T.Ring k A) : ∃ x, A x ∧ T.loan k x := by
    apply Classical.byContradiction
    intro u
    exact no ⟨A,a,fun x t v => u ⟨x,t,v⟩⟩
  obtain ⟨A,ra,_⟩ := survives r r.empty e (vacant k) early0.nearAny
  obtain ⟨x,u,l⟩ := point _ ra
  obtain ⟨B,rb,n⟩ := removeOne r l
  obtain ⟨y,v,p⟩ := point _ rb
  obtain ⟨C,rc,t,w⟩ := removeTwo r l p
  exact allLoans r h s ra rb rc (T.separate ra rb s u n) (T.separate ra rc s u t)
    (T.separate rb rc s v w) point


private theorem sevenMass {p q v : Nat} (h : v≤7) (f : 4≤p)
    (w : 2≤q) (b : p+q≤v) : p≤5 ∧ q<4 ∧ ∀ t : Nat, 2≤t → p+q+t≤v → False := by
  refine ⟨by omega,by omega,?_⟩
  intro t a c
  omega

include r in
theorem findSide (h : T.q k≤7) (e : k∈T.E) (n : ∀ x, ¬T.major k x)
    (s : ∀ x, T.active k x → T.splitAt k x) : ∃ x y a, T.Side k x y a := by
  obtain ⟨A,d,c⟩ := clean7 r h e s
  have free (x) (m : A x) : T.loose k x := by
    have u : T.active k x := ⟨A,d,m⟩
    refine ⟨s x u,?_⟩
    intro j f
    by_cases t : j=k
    · subst j; exact n x f
    exact c x m ⟨u,j,t,f⟩
  obtain ⟨x,y,g,z,v⟩ := T.two d
  have ax := free x z
  have ay := free y v
  have miss : ¬T.core k x := fun w => n x ⟨ax.1,w⟩
  unfold core at miss
  obtain ⟨B,u⟩ := Classical.not_forall.mp miss
  obtain ⟨b,o⟩ := Classical.not_imp.mp u
  have db : disj A B := T.separate d b s z o
  have four := massClean d c
  have two := massTwo b
  have bd := massBound T k (fun p => A p ∨ B p)
  rw [← merged T k db] at bd
  obtain ⟨am,bm,cm⟩ := sevenMass h four two bd
  have yes : ∃ a, B a ∧ T.loan k a := by
    apply Classical.byContradiction
    intro none
    exact Nat.not_le_of_gt bm (massClean b (fun t g m => none ⟨t,g,m⟩))
  obtain ⟨a,f,t⟩ := yes
  refine ⟨x,y,a,ax,ay,t,massDuo d c am z v g,?_⟩
  intro S m q
  apply Classical.byContradiction
  intro u
  exact cm _ (massTwo m) (massThree T k db (T.separate d m s z q) (T.separate b m s f u))

#print axioms findSide
end Flex.Board
