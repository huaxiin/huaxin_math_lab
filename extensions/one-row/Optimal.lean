import Characterization
import Compact
open Relay Relay.Mark
namespace StripBook.Higher

abbrev Square := Int × Int
def whole (p : Board Square) : StripGeometry.Board := fun x y => p (x,y) = black
def located (S : List Square) (p : Board Square) : StripGeometry.Board :=
  fun x y => (x,y) ∈ S ∧ whole p x y
def alarm (S : List Square) (p : Board Square) : Prop :=
  ¬ StripGeometry.StripSafe (located S p)
def PlaneDefense : Prop :=
  ∃ I : Board Square → Prop, I (fun _ => free) ∧
    (∀ p, I p → StripGeometry.StripSafe (whole p)) ∧
    (∀ p, I p → ∀ x, p x = free → ∃ q, I q ∧ Full p x q)

theorem subSafe {a b : StripGeometry.Board} (h : ∀ x y, a x y → b x y)
    (s : StripGeometry.StripSafe b) : StripGeometry.StripSafe a :=
  ⟨fun x y d hd r => s.across x y d hd (fun i t => h _ _ (r i t)),
   fun x y r => s.vertical x y (fun i t => h _ _ (r i t))⟩

theorem small (S : List Square) : LocalCompact.supported S (alarm S) := by
  intro p q eq e h
  apply e
  apply subSafe _ h
  rintro x y ⟨m,b⟩
  exact ⟨m,(eq _ m).symm.trans b⟩

theorem larger (S T : List Square) (sub : S ⊆ T) (p : Board Square) :
    alarm S p → alarm T p :=
  fun e h => e (subSafe (fun _ _ r => ⟨sub r.1,r.2⟩) h)

theorem lineFinite (f : Int → Square) :
    ∃ S : List Square, ∀ i, StripGeometry.inside 7 i → f i ∈ S := by
  refine ⟨(List.range 7).map (fun j : Nat => f (j : Int)),?_⟩
  intro i hi
  unfold StripGeometry.inside at hi
  exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by congr; omega⟩

theorem everyLine (p : Board Square) (ok : ¬ ∃ S, alarm S p) :
    StripGeometry.StripSafe (whole p) := by
  have safe (S) : StripGeometry.StripSafe (located S p) :=
    Classical.byContradiction (fun h => ok ⟨S,h⟩)
  constructor
  · intro x y d e h
    obtain ⟨S,v⟩ := lineFinite (fun i => (x+i,y+d*i))
    exact (safe S).across x y d e (fun i u => ⟨v i u,h i u⟩)
  · intro x y h
    obtain ⟨S,v⟩ := lineFinite (fun i => (x,y+i))
    exact (safe S).vertical x y (fun i u => ⟨v i u,h i u⟩)

def liftCell (h r : Nat) (u : Square) : Option (Cell h) :=
  if e : 0 ≤ u.2 + (r : Int) ∧ u.2 + (r : Int) < (h : Int) then
    some (u.1,⟨(u.2+(r : Int)).toNat,by omega⟩)
  else none

theorem injectLift (h r : Nat) : PartialInj (liftCell h r) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ c a b
  simp only [liftCell] at a b
  split at a <;> split at b <;> try contradiction
  have eq := Option.some.inj (a.trans b.symm)
  have xs := (Prod.mk.inj eq).1
  have ys := congrArg Fin.val (Prod.mk.inj eq).2
  simp only at ys
  exact Prod.ext xs (by simp; omega)

theorem boundHeight (S : List Square) :
    ∃ r : Nat, ∀ u ∈ S, -(r:Int) ≤ u.2 ∧ u.2 ≤ (r:Int) := by
  induction S with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨r+a.2.natAbs,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with e|e
    · subst u; omega
    have := h u e
    omega

theorem eachTest (cofinal : ∀ k : Nat, ∃ h ≥ k, RealDefense h)
    (S : List Square) : Defends (alarm S) := by
  obtain ⟨r,tr⟩ := boundHeight S
  obtain ⟨h,he,I,init,safe,play⟩ := cofinal (2*r+1)
  have core : Defends (unsafeStrip (n:=h)) := by
    refine ⟨I,init,fun p hp z => z (safe p hp),?_⟩
    intro p hp x hx
    obtain ⟨q,hq,t⟩ := play p hp x hx
    exact ⟨q,hq,t.1⟩
  refine pull (liftCell h r) (injectLift h r) ?_ core
  intro p q fit fail s
  have loc (x y : Int) (b : located S q x y) : grid p x (y+r) := by
    have bound : -(r:Int) ≤ y ∧ y ≤ (r:Int) := tr (x,y) b.1
    let t : Fin h := ⟨(y+r).toNat,by omega⟩
    have label : liftCell h r (x,y) = some (x,t) := by
      simp only [liftCell]
      rw [dite_eq_left (by omega)]
    refine ⟨t,by dsimp [t];omega,(fit (x,y) (x,t) label).symm.trans b.2⟩
  apply fail
  constructor
  · intro x y d hd g
    apply s.across x (y+r) d hd
    intro i hi
    rw [show y+r+d*i=y+d*i+r by omega]
    exact loc _ _ (g i hi)
  · intro x y g
    apply s.vertical x (y+r)
    intro i hi
    rw [show y+r+i=y+i+r by omega]
    exact loc _ _ (g i hi)

/-- A sequence of unbounded heights is sufficient. The strategies at
    those heights are not required to agree on their overlaps. -/
theorem planeFromStrips (h : ∀ k : Nat, ∃ n ≥ k, RealDefense n) : PlaneDefense := by
  have y := LocalCompact.combine alarm larger small (eachTest h)
  have monot : BlackMono (fun p => ∃ S, alarm S p) := by
    rintro p q use ⟨S,b⟩
    exact ⟨S,fun c => b (subSafe (fun x y g => ⟨g.1,use (x,y) g.2⟩) c)⟩
  obtain ⟨I,init,safe,play⟩ := noPass monot y
  exact ⟨I,init,fun p hp => everyLine p (safe p hp),play⟩

theorem stripsFromPlane (v : PlaneDefense) (h : Nat) : RealDefense h := by
  let f : Cell h → Square := fun t => (t.1, (t.2.val:Int))
  have f_inj : ∀ i j, f i = f j → i=j := by
    rintro ⟨a,i⟩ ⟨b,j⟩ s
    simp only [f,Prod.mk.injEq] at s
    exact Prod.ext s.1 (Fin.ext (by simp;omega))
  obtain ⟨I,init,safe,play⟩ := v
  have defends : Defends (fun p => ¬ StripGeometry.StripSafe (whole p)) := by
    refine ⟨I,init,fun p hp f => f (safe p hp),?_⟩
    intro p hp x hx
    obtain ⟨q,hq,s⟩ := play p hp x hx
    exact ⟨q,hq,s.1⟩
  have t : Defends (unsafeStrip (n:=h)) := by
    refine restrict f f_inj ?_ defends
    intro p bad safe
    apply bad
    apply subSafe _ safe
    rintro x y ⟨i,rfl,iB⟩
    exact iB
  obtain ⟨J,empty,g,u⟩ := noPass monotone t
  exact ⟨J,empty,fun p hp => Classical.byContradiction (g p hp),u⟩

theorem cofinalIff : (∀ k : Nat, ∃ n ≥ k, RealDefense n) ↔ PlaneDefense :=
  ⟨planeFromStrips, fun p k => ⟨k,Nat.le_refl _,stripsFromPlane p k⟩⟩

end StripBook.Higher

namespace StripBook.Higher.Jagged

theorem shorter {r n : Nat} (le : r ≤ n) (h : J n) : J r := by
  obtain ⟨I,c⟩ := h
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  exact c.safe p hp ⟨g,subCap le hg,t⟩

def attainable (h : Nat) :=
  ∃ m n : Nat, 6 ≤ m ∧ 6 ≤ n ∧ h ≤ m+1+n ∧ RowModel m n

/-- Exact optimization within the one-row model, also with unequal end heights. -/
theorem best (h : Nat) : attainable h ↔ J (max 6 (h/2)) := by
  constructor
  · rintro ⟨m,n,hm,hn,s,r⟩
    obtain ⟨x,y⟩ := (exactModel hm hn).mp r
    by_cases le : m ≤ n
    · exact shorter (by omega) y
    exact shorter (by omega) x
  intro x
  exact ⟨_,_,Nat.le_max_left _ _,Nat.le_max_left _ _,by omega,toRowModel x x⟩

theorem fromModel {h : Nat} (a : attainable h) : RealDefense h := by
  obtain ⟨m,n,hm,hn,s,r⟩ := a
  obtain ⟨x,y⟩ := (exactModel hm hn).mp r
  exact singleRow hm hn x y s

theorem modelLimit : (∀ h, attainable h) ↔ (∀ k : Nat, ∃ n ≥ k, J n) := by
  constructor
  · intro a k
    exact ⟨_,by omega,(best (2*k)).mp (a _)⟩
  intro j h
  obtain ⟨n,t,x⟩ := j (max 6 (h/2))
  exact (best h).mpr (shorter t x)

theorem fullPlane (x : ∀ k : Nat, ∃ n ≥ k, J n) : PlaneDefense :=
  planeFromStrips (fun h => ⟨h,Nat.le_refl _,fromModel (modelLimit.mpr x h)⟩)

#print axioms best
#print axioms modelLimit
#print axioms fullPlane
end StripBook.Higher.Jagged

