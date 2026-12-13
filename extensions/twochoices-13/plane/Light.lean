import Hexagon
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat} {x y a b : X}
variable (r : Rule T)
private theorem arithmetic {a b q : Nat} (u : 1≤a) (v : 1≤b) (e : q≤6)
    (w : 2+(2+(a+(b+0)))≤q) : q=6 ∧ a=1 ∧ b=1 := by omega

include r in
theorem light (e : k∈T.E) (h : T.q k ≤ 6) :
    T.q k=6 ∧ (T.rigid k ∨ T.thin k) := by
  by_cases p : ∃ x, T.major k x
  · obtain ⟨x,u⟩ := p
    have m := whenMajor u h
    exact ⟨m.2,.inl m.1⟩
  have sp (x) (v : T.active k x) : T.splitAt k x := by
    by_cases a : ∃ j, j≠k ∧ T.active j x
    · exact ⟨v,a⟩
    exact False.elim (noAlone r h ⟨v,a⟩)
  obtain ⟨A,ra,clean⟩ := uncovered r h e sp
  have free (x) (m : A x) : T.loose k x := by
    have u : T.active k x := ⟨A,ra,m⟩
    refine ⟨sp x u,?_⟩
    intro j g
    by_cases t : j=k
    · subst j; exact p ⟨x,g⟩
    exact clean x m ⟨u,j,t,g⟩
  obtain ⟨x,y,n,i,j⟩ := T.two ra
  have ax := free x i
  have ay := free y j
  have miss : ¬T.core k x := fun v => p ⟨x,ax.1,v⟩
  unfold core at miss
  obtain ⟨B,u⟩ := Classical.not_forall.mp miss
  obtain ⟨rb,f⟩ := Classical.not_imp.mp u
  have dis : disj A B := T.separate ra rb sp i f
  obtain ⟨a,b,m,c,d⟩ := T.two rb
  have aa : T.active k a := ⟨B,rb,c⟩
  have bb : T.active k b := ⟨B,rb,d⟩
  have nd : [x,y,a,b].Nodup := by
    simp [n,m,dis.ne i c,dis.ne i d,dis.ne j c,dis.ne j d]
  have on : ∀ z∈[x,y,a,b], T.active k z := by simp [ax.1.1,ay.1.1,aa,bb]
  have lo := lowV _ nd on
  have axc := looseQ ax
  have ayc := looseQ ay
  have ca := contributes aa
  have cb := contributes bb
  simp only [t1,t0] at lo
  rw [axc,ayc] at lo
  have ar := arithmetic ca cb h lo
  have cov := exactV _ nd on (by simp [axc,ayc,ar.1,ar.2.1,ar.2.2])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cov
  have da : T.duo k x y := by
    apply duoOf ra n
    intro z q
    have s := cov z ⟨A,ra,q⟩
    have v := dis z q
    grind only
  have db : T.duo k a b := by
    apply duoOf rb m
    intro z q
    have s := cov z ⟨B,rb,q⟩
    have v := dis z
    grind only
  exact ⟨ar.1,.inr ⟨x,y,a,b,ax,ay,floorQ aa ar.2.1,floorQ bb ar.2.2,da,db,cov⟩⟩

include r in
theorem six (e : k∈T.E) : 6≤T.q k := by
  by_cases q : 6≤T.q k
  · exact q
  have t := light r e (by omega)
  omega

theorem differentRoles (u : T.loose k x) (l : T.loan k a) : x ≠ a :=
  fun d => noMain u (d.symm ▸ l)

theorem Block.notMajor (t : T.Block k x y a b) (z : X) : ¬T.major k z := by
  intro m
  -- A point in a compulsory cycle must appear in each of these two disjoint pairs.
  have f := m.2 _ t.uv.2
  have g := m.2 _ t.ab.2
  have i := differentRoles t.first t.third
  have j := differentRoles t.first t.fourth
  have l := differentRoles t.second t.third
  have p := differentRoles t.second t.fourth
  grind only

theorem Block.secondOnly {z : X} (t : T.Block k x y a b) (u : T.loose k z) : z=x ∨ z=y := by
  have i := differentRoles u t.third
  have j := differentRoles u t.fourth
  have e := t.all _ u.1.1
  grind only

theorem Block.rev (t : T.Block k x y a b) : T.Block k y x a b :=
  ⟨t.second,t.first,t.third,t.fourth,duoSymm t.uv,t.ab,
    fun z s => by have := t.all z s;grind only⟩

theorem Block.alt (t : T.Block k x y a b) : T.Block k x y b a :=
  ⟨t.first,t.second,t.fourth,t.third,t.uv,duoSymm t.ab,
    fun z s => by have := t.all z s;grind only⟩

#print axioms light
end Flex.Board
