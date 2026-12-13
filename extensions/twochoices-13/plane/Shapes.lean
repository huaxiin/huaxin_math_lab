import Prices
noncomputable section
open Classical
namespace Flex.Board
universe u
variable {X : Type u} {T : Board X} {k : Nat} {x y a b : X} {S : X → Prop}
variable (r : Rule T)

def duo (T : Board X) (k : Nat) (x y : X) :=
  x≠y ∧ T.Ring k (fun z => z=x ∨ z=y)

structure TypeR (T : Board X) (k : Nat) (x y : X) : Prop where
  ne : x≠y
  fst : T.major k x
  snd : T.major k y
  all : ∀ z, T.active k z → z=x ∨ z=y

structure Block (T : Board X) (k : Nat) (x y a b : X) : Prop where
  first : T.loose k x
  second : T.loose k y
  third : T.loan k a
  fourth : T.loan k b
  uv : T.duo k x y
  ab : T.duo k a b
  all : ∀ z, T.active k z → z=x ∨ z=y ∨ z=a ∨ z=b

def rigid (T : Board X) (k : Nat) := ∃ x y, T.TypeR k x y
def thin (T : Board X) (k : Nat) := ∃ x y a b, T.Block k x y a b

theorem duoOf (s : T.Ring k S) (d : x≠y) (q : ∀ z, S z → z=x ∨ z=y) :
    T.duo k x y := by
  obtain ⟨i,j,n,u,v⟩ := T.two s
  have l := q i u
  have h := q j v
  have eq : S = (fun z => z=x ∨ z=y) := by
    funext z
    apply propext
    exact ⟨q z,by intro e;grind only⟩
  exact ⟨d,eq ▸ s⟩

theorem duoSymm (s : T.duo k x y) : T.duo k y x :=
  duoOf s.2 s.1.symm (fun _ w => w.symm)

theorem memberTwo (s : T.Ring k S) (e : ∀ i,S i → i=x ∨ i=y) : S x ∧ S y := by
  obtain ⟨i,j,n,u,v⟩ := T.two s
  have m := e i u
  have f := e j v
  grind only

theorem lessTwo (a : T.active k x) (b : T.active k y) (m : x≠y) :
    T.units k x + T.units k y ≤ T.q k := by
  have z := lowV (T:=T) (k:=k) [x,y] (by simp [m]) (by simp [a,b])
  simpa using z

theorem fullTwo (a : T.active k x) (b : T.active k y) (m : x≠y)
    (u : T.q k ≤ T.units k x+T.units k y) :
    ∀ z, T.active k z → z=x ∨ z=y := by
  have p := exactV (T:=T) (k:=k) [x,y] (by simp [m]) (by simp [a,b]) (by simpa using u)
  simpa using p

theorem whenMajor (p : T.major k x) (h : T.q k ≤ 6) : T.rigid k ∧ T.q k=6 := by
  obtain ⟨y,t⟩ := T.uses p.1.1
  have ny := t.2.2.1
  have c := T.contrast p.1 p.2 t
  obtain ⟨S,m,_⟩ := p.1.1
  have a : T.active k y := ⟨S,m,c _ m⟩
  have wy := lessTwo p.1.1 a ny
  have wx := mainQ p
  have u : T.splitAt k y := by
    by_cases e : ∃ i, i≠k ∧ T.active i y
    · exact ⟨a,e⟩
    have f := soloQ (show T.alone k y from ⟨a,e⟩);omega
  have y0 : T.major k y := ⟨u,c⟩
  have z := mainQ y0
  exact ⟨⟨x,y,ny,p,y0,fullTwo p.1.1 a ny (by omega)⟩,by omega⟩

include r in
theorem noAlone (h : T.q k ≤ 6) (p : T.alone k x) : False := by
  have w := soloQ p
  obtain ⟨A,s,u⟩ := p.1
  obtain ⟨y,v,g⟩ := s.next _ u
  have ya : T.active k y := ⟨A,s,v⟩
  have n := g.1
  have d := lessTwo p.1 ya n
  -- Every other active site must be borrowed: at weight 2 it
  -- would be the only other vertex, and hence critical.
  have only (z) (e : T.active k z) (m : x≠z) : T.loan k z := by
    have f := lessTwo p.1 e m
    by_cases t : T.units k z=1
    · exact floorQ e t
    have g1 := contributes e
    have v0 := fullTwo p.1 e m (by omega)
    have co : T.core k z := fun S a =>
      (memberTwo a (fun i r => v0 i ⟨_,a,r⟩)).2
    by_cases a : ∃ i, i≠k ∧ T.active i z
    · have q := mainQ (show T.major k z from ⟨⟨e,a⟩,co⟩)
      omega
    have q := soloQ (show T.alone k z from ⟨e,a⟩)
    omega
  have ly := only _ ya n
  obtain ⟨B,o,r0⟩ := removeOne r ly
  obtain ⟨l,i,j,k0,z⟩ := T.two o
  have z0 : ∃ z, B z ∧ x≠z := by
    by_cases e : x=l
    · exact ⟨i,z,fun v => j (e.symm.trans v)⟩
    exact ⟨l,k0,e⟩
  obtain ⟨q,bq,xq⟩ := z0
  have yq : y≠q := fun e => r0 (e.symm ▸ bq)
  have qa : T.active k q := ⟨B,o,bq⟩
  have lq := only q qa xq
  obtain ⟨C,m,t1,t2⟩ := removeTwo r ly lq
  have cover := exactV (T:=T) (k:=k) [x,y,q]
    (by simp [n,xq,yq]) (by simp [p.1,ya,qa])
    (by simp [w,loanQ r ly,loanQ r lq,h])
  have single (z) (u : C z) : z=x := by
    have b := cover z ⟨C,m,u⟩
    simp at b;grind only
  obtain ⟨a,b,t,i,j⟩ := T.two m
  exact t ((single a i).trans (single b j).symm)

#print axioms noAlone
end Flex.Board
