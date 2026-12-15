module
public import Arena
@[expose] public section
/-! # An additive lower bound in an asynchronous product

A non-calm position must be handled first. Black can require an immediate
local answer there. In a calm position of odd value, an unanswered attack
gains a unit. A free White move in another calm component costs it at most
one unit. If both values are even, losing just one unit preserves the
ceiling. A decreasing natural rank rules out any waiting forever argument.
-/
namespace Contacts.Arena
structure Meter (A : Arena) where
  rank : A.S → Nat
  val : A.S → Nat
  doom : A.S → Prop
  calm : A.S → Prop

def combine {A D} (p : Meter A) (q : Meter D) : Meter (prod A D) where
  rank s := p.rank s.1 + q.rank s.2
  val s := p.val s.1 + q.val s.2
  doom s := p.doom s.1 ∨ q.doom s.2
  calm s := p.calm s.1 ∧ q.calm s.2

def Push {A} (p : Meter A) (s : A.S) (before after : A.S → Prop) :=
  ∃ i, ∀ t, A.B s i t → p.rank t < p.rank s ∧ before t ∧ ∀ u, A.W t u → after u

structure Pressure {A} (p : Meter A) : Prop where
  drop : ∀ {x y}, A.W x y → p.rank y ≤ p.rank x
  free : ∀ {x y}, p.calm x → A.W x y → p.val x ≤ p.val y+1
  fatal : ∀ {s}, A.good s → p.doom s → Push p s p.doom p.doom
  force : ∀ {s}, A.good s → ¬p.doom s → ¬p.calm s →
    Push p s p.doom (fun u => p.doom u ∨ p.val s ≤ p.val u)
  odd : ∀ {s}, A.good s → ¬p.doom s → p.calm s → p.val s%2=1 →
    Push p s (fun t => p.val s < p.val t) (fun u => p.val s ≤ p.val u)
  excess : ∀ {s}, A.good s → ¬p.doom s → p.calm s → 2*A.cost s < p.val s →
    Push p s (fun t => p.val s ≤ p.val t) (fun u => p.val s ≤ p.val u+1)

theorem pressure_prod {A D} {p : Meter A} {q : Meter D} (a : Pressure p) (d : Pressure q) :
    Pressure (combine p q) where
  drop := by
    rintro ⟨x,y⟩ ⟨t,u⟩ h
    change ((A.W x t ∧ u=y) ∨ (D.W y u ∧ t=x)) at h
    change p.rank t + q.rank u ≤ p.rank x + q.rank y
    rcases h with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact Nat.add_le_add_right (a.drop w) _
    · exact Nat.add_le_add_left (d.drop w) _
  free := by
    rintro ⟨x,y⟩ ⟨t,u⟩ ⟨hx,hy⟩ h
    change ((A.W x t ∧ u=y) ∨ (D.W y u ∧ t=x)) at h
    change p.val t + q.val u + 1 ≥ p.val x + q.val y
    change p.calm x at hx
    change q.calm y at hy
    rcases h with ⟨w,rfl⟩|⟨w,rfl⟩
    · have := a.free hx w; omega
    · have := d.free hy w; omega
  fatal := by
    rintro ⟨x,y⟩ ⟨gx,gy⟩ (h|h)
    · obtain ⟨i,t⟩ := a.fatal gx h
      refine ⟨.inl i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change w=y at e; subst w
      obtain ⟨lt,f,r⟩ := t _ b
      refine ⟨Nat.add_lt_add_right lt _,.inl f,?_⟩
      rintro ⟨u,v⟩ (⟨m,_⟩|⟨_,l⟩)
      · exact .inl (r _ m)
      · change u=z at l; subst u; exact .inl f
    · obtain ⟨i,t⟩ := d.fatal gy h
      refine ⟨.inr i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change z=x at e; subst z
      obtain ⟨lt,f,r⟩ := t _ b
      refine ⟨Nat.add_lt_add_left lt _,.inr f,?_⟩
      rintro ⟨u,v⟩ (⟨_,l⟩|⟨m,_⟩)
      · change v=w at l; subst v; exact .inr f
      · exact .inr (r _ m)
  force := by
    rintro ⟨x,y⟩ ⟨gx,gy⟩ n c
    by_cases h : p.calm x
    · have bad : ¬q.calm y := fun z => c ⟨h,z⟩
      obtain ⟨i,t⟩ := d.force gy (fun z => n (.inr z)) bad
      refine ⟨.inr i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change z=x at e; subst z
      obtain ⟨lt,f,r⟩ := t _ b
      refine ⟨Nat.add_lt_add_left lt _,.inr f,?_⟩
      rintro ⟨u,v⟩ (⟨_,l⟩|⟨m,l⟩)
      · change v=w at l; subst v; exact .inl (.inr f)
      · change u=x at l; subst u
        rcases r _ m with r|r
        · exact .inl (.inr r)
        · exact .inr (Nat.add_le_add_left r _)
    · obtain ⟨i,t⟩ := a.force gx (fun z => n (.inl z)) h
      refine ⟨.inl i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change w=y at e; subst w
      obtain ⟨lt,f,r⟩ := t _ b
      refine ⟨Nat.add_lt_add_right lt _,.inl f,?_⟩
      rintro ⟨u,v⟩ (⟨m,l⟩|⟨_,l⟩)
      · change v=y at l; subst v
        rcases r _ m with r|r
        · exact .inl (.inl r)
        · exact .inr (Nat.add_le_add_right r _)
      · change u=z at l; subst u; exact .inl (.inl f)
  odd := by
    rintro ⟨x,y⟩ ⟨gx,gy⟩ n ⟨cx,cy⟩ odd
    change (p.val x + q.val y)%2=1 at odd
    by_cases h : p.val x%2=1
    · obtain ⟨i,t⟩ := a.odd gx (fun z => n (.inl z)) cx h
      refine ⟨.inl i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change w=y at e; subst w
      obtain ⟨lt,f,r⟩ := t z b
      change p.val x < p.val z at f
      refine ⟨Nat.add_lt_add_right lt _,Nat.add_lt_add_right f _,?_⟩
      rintro ⟨u,v⟩ (⟨m,l⟩|⟨m,l⟩)
      · change v=y at l; subst v; exact Nat.add_le_add_right (r _ m) _
      · change u=z at l; subst u
        have hv : q.val y ≤ q.val v+1 := d.free cy m
        change p.val x + q.val y ≤ p.val z + q.val v
        omega
    · obtain ⟨i,t⟩ := d.odd gy (fun z => n (.inr z)) cy (show q.val y%2=1 by omega)
      refine ⟨.inr i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change z=x at e; subst z
      obtain ⟨lt,f,r⟩ := t w b
      change q.val y < q.val w at f
      refine ⟨Nat.add_lt_add_left lt _,Nat.add_lt_add_left f _,?_⟩
      rintro ⟨u,v⟩ (⟨m,l⟩|⟨m,l⟩)
      · change v=w at l; subst v
        have hu : p.val x ≤ p.val u+1 := a.free cx m
        change p.val x + q.val y ≤ p.val u + q.val w
        omega
      · change u=x at l; subst u; exact Nat.add_le_add_left (r _ m) _
  excess := by
    rintro ⟨x,y⟩ ⟨gx,gy⟩ n ⟨cx,cy⟩ pos
    change 2*(A.cost x + D.cost y) < p.val x + q.val y at pos
    by_cases h : 2*A.cost x < p.val x
    · obtain ⟨i,t⟩ := a.excess gx (fun z => n (.inl z)) cx h
      refine ⟨.inl i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change w=y at e; subst w
      obtain ⟨lt,f,r⟩ := t z b
      change p.val x ≤ p.val z at f
      refine ⟨Nat.add_lt_add_right lt _,Nat.add_le_add_right f _,?_⟩
      rintro ⟨u,v⟩ (⟨m,l⟩|⟨m,l⟩)
      · change v=y at l; subst v
        have hu : p.val x ≤ p.val u+1 := r _ m
        change p.val x+q.val y ≤ p.val u+q.val y+1
        omega
      · change u=z at l; subst u
        have hv : q.val y ≤ q.val v+1 := d.free cy m
        change p.val x+q.val y ≤ p.val z+q.val v+1
        omega
    · obtain ⟨i,t⟩ := d.excess gy (fun z => n (.inr z)) cy (show 2*D.cost y < q.val y by omega)
      refine ⟨.inr i,?_⟩
      rintro ⟨z,w⟩ ⟨b,e⟩
      change z=x at e; subst z
      obtain ⟨lt,f,r⟩ := t w b
      change q.val y ≤ q.val w at f
      refine ⟨Nat.add_lt_add_left lt _,Nat.add_le_add_left f _,?_⟩
      rintro ⟨u,v⟩ (⟨m,l⟩|⟨m,l⟩)
      · change v=w at l; subst v
        have hu : p.val x ≤ p.val u+1 := a.free cx m
        change p.val x+q.val y ≤ p.val u+q.val w+1
        omega
      · change u=x at l; subst u
        have hv : q.val y ≤ q.val v+1 := r _ m
        change p.val x+q.val y ≤ p.val x+q.val v+1
        omega

theorem necessary {A} {p : Meter A} (a : Pressure p) {s r} (h : A.Wins s r) :
    ¬p.doom s ∧ p.val s ≤ 2*r := by
  obtain ⟨g,c,play⟩ := wins_closed h
  have recover : ∀ {F H}, Push p s F H →
      ∃ t u, F t ∧ H u ∧ ¬p.doom u ∧ p.val u ≤ 2*r := by
    rintro F H ⟨i,z⟩
    obtain ⟨t,u,b,w,v⟩ := play i
    obtain ⟨d,f,q⟩ := z t b
    have lt := Nat.lt_of_le_of_lt (a.drop w) d
    exact ⟨t,u,f,q _ w,necessary a v⟩
  have nd : ¬p.doom s := by
    intro x
    obtain ⟨_,_,_,f,n,_⟩ := recover (a.fatal g x)
    exact n f
  refine ⟨nd,?_⟩
  by_cases e : p.calm s
  · by_cases odd : p.val s%2=1
    · obtain ⟨_,u,_,le,_,u0⟩ := recover (a.odd g nd e odd)
      exact Nat.le_trans le u0
    · by_cases big : 2*A.cost s < p.val s
      · obtain ⟨_,u,_,le,_,u0⟩ := recover (a.excess g nd e big)
        omega
      · omega
  · obtain ⟨_,u,_,f,n,le⟩ := recover (a.force g nd e)
    exact Nat.le_trans (f.resolve_left n) le
termination_by p.rank s

#print axioms pressure_prod
#print axioms necessary
end Contacts.Arena
