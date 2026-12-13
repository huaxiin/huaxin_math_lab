import Shapes
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat} {x y a b : X}
variable (r : Rule T)
variable {A B C : X → Prop}
def disj (A B : X → Prop) := ∀ i, A i → ¬ B i

theorem disj.ne (d : disj A B) (u : A x) (v : B y) : x≠y :=
  fun e => d x u (e.symm ▸ v)

include r in
theorem noThree (h : T.q k ≤ 6) (ra : T.Ring k A) (rb : T.Ring k B)
    (rc : T.Ring k C) (ab : disj A B) (ac : disj A C) (bc : disj B C) : False := by
  obtain ⟨a,b,l,sa,sb⟩ := T.two ra
  obtain ⟨c,d,m,sc,sd⟩ := T.two rb
  obtain ⟨e,f,n,se,sf⟩ := T.two rc
  have aa : T.active k a := ⟨A,ra,sa⟩
  have bb : T.active k b := ⟨A,ra,sb⟩
  have cc : T.active k c := ⟨B,rb,sc⟩
  have dd : T.active k d := ⟨B,rb,sd⟩
  have ee : T.active k e := ⟨C,rc,se⟩
  have ff : T.active k f := ⟨C,rc,sf⟩
  have nd : [a,b,c,d,e,f].Nodup := by
    simp [l,m,n,ab.ne sa sc,ab.ne sa sd,ab.ne sb sc,ab.ne sb sd,ac.ne sa se,
      ac.ne sa sf,ac.ne sb se,ac.ne sb sf,bc.ne sc se,bc.ne sc sf,bc.ne sd se,bc.ne sd sf]
  have on : ∀ x∈[a,b,c,d,e,f], T.active k x := by simp [aa,bb,cc,dd,ee,ff]
  have bound := lowV _ nd on
  simp only [t1,t0] at bound
  have w1 := contributes aa
  have w2 := contributes bb
  have w3 := contributes cc
  have w4 := contributes dd
  have w5 := contributes ee
  have w6 := contributes ff
  have cov := exactV _ nd on (by simp only [t1,t0];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cov
  have ap (z) (v : A z) : z=a ∨ z=b := by
    have t := cov z ⟨_,ra,v⟩
    have u := ab z v
    have w := ac z v
    grind only
  have bp (z) (v : B z) : z=c ∨ z=d := by
    have t := cov z ⟨_,rb,v⟩
    have u := ab z
    have w := bc z v
    grind only
  have cp (z) (v : C z) : z=e ∨ z=f := by
    have t := cov z ⟨_,rc,v⟩
    have u := ac z
    have w := bc z
    grind only
  have al (z) (v : A z) : T.loan k z := by
    rcases ap z v with rfl|rfl
    · exact floorQ aa (by omega)
    exact floorQ bb (by omega)
  have bl (z) (v : B z) : T.loan k z := by
    rcases bp z v with rfl|rfl
    · exact floorQ cc (by omega)
    exact floorQ dd (by omega)
  have nsp (z) (v : T.active k z) : T.splitAt k z := by
    have t := cov z v
    exact activeLoan (floorQ v (by rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> omega))
  apply noTransversal r al bl (floorQ ee (by omega)) (fun _ _ => ab.ne)
    (fun u => ac e u se) (fun u => bc e u se) _ (T.two ra) (T.two rb)
  intro i j ha hb S sr
  by_cases si : S i
  · exact .inl si
  by_cases sj : S j
  · exact .inr (.inl sj)
  by_cases sk : S e
  · exact .inr (.inr sk)
  obtain ⟨z,sz⟩ := sr.some
  have u := cov z ⟨_,sr,sz⟩
  have ua := T.separate ra sr nsp ha si z
  have ub := T.separate rb sr nsp hb sj z
  have uc := T.separate rc sr nsp se sk z
  grind only

include r in
theorem uncovered (h : T.q k ≤ 6) (e : k∈T.E)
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
  exact noThree r h ra rb rc (T.separate ra rb s u n) (T.separate ra rc s u t)
    (T.separate rb rc s v w)

#print axioms uncovered
end Flex.Board
