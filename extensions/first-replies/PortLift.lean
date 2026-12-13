import Criterion
open Relay Relay.Mark
namespace Threats.PortLift

/- A physical port is a nonempty set of cells that represents one
   abstract vertex. When a port becomes black, the same local step
   must be possible with no white reply, freeing that reply for the
   abstract game. No bound on board size, degree or horizon. -/
universe u v
variable {X : Type u} {Y : Type v}

def dark (Q : Y → X → Prop) (p : Board X) (i : Y) :=
  ∀ j, Q i j → p j=black

def paid (Q : Y → X → Prop) (p : Board X) (i : Y) :=
  ∃ j, Q i j ∧ p j=white

def joined (Q : Y → X → Prop) (p : Board X) (r : Board Y) :=
  (∀ i, dark Q p i → r i=black) ∧ (∀ i, r i=white → paid Q p i)

def lifted (Q : Y → X → Prop) (L : List Y → Prop) (p : Board X) :=
  ∃ g, L g ∧ ∀ i ∈ g, dark Q p i

structure Supply (Q : Y → X → Prop) (bad I : Board X → Prop) : Prop where
  nonempty : ∀ i, ∃ j, Q i j
  distinct : ∀ i j x, Q i x → Q j x → i=j
  empty : I (fun _ => free)
  safe : ∀ p, I p → ¬ bad p
  extra : ∀ p r, I p → Extra p r → I r
  play : ∀ p, I p → ∀ x, p x=free → ∃ q, I q ∧ Turn p x q ∧
    (∀ i, Q i x → dark Q q i → ∀ j, ¬ New p q j)

variable {Q : Y → X → Prop} {bad I : Board X → Prop}
variable {p q s : Board X} {r r' : Board Y} {x : X} {i : Y}

theorem darkBefore (t : Turn p x q) (a : dark Q q i) (h : ¬ Q i x) :
    dark Q p i := by
  intro y m
  have n : y≠x := fun e => h (e ▸ m)
  rcases t.rest y n with e|e
  · exact e.symm.trans (a y m)
  cases e.2.symm.trans (a y m)

theorem keepsWhite (t : Turn p x q) (a : paid Q p i) : paid Q q i := by
  obtain ⟨y,m,e⟩ := a
  have n : y≠x := by intro k; subst y; cases t.legal.symm.trans e
  refine ⟨y,m,?_⟩
  exact (t.rest y n).elim (fun r => r.trans e) (fun r => r.2)

theorem implement (q : Board X) (w : Turn r i r')
    (h : ∀ j, dark Q q j → r' j=black)
    (old : ∀ j, r j=white → paid Q q j) :
    ∃ s, Extra q s ∧ (∀ j k, New q s j → New q s k → j=k) ∧ joined Q s r' := by
  classical
  have missing (j) (hj : r' j=white) (u : ¬ paid Q q j) :
      New r r' j ∧ ∃ y, Q j y ∧ q y=free := by
    constructor
    · have n : j≠i := by intro e; subst j; cases w.attack.symm.trans hj
      exact (w.rest j n).elim (fun t => False.elim (u (old j (t.symm.trans hj)))) id
    apply Classical.byContradiction
    intro none
    have a : dark Q q j := by
      intro y m
      cases e : q y with
      | black => rfl
      | white => exact False.elim (u ⟨_,m,e⟩)
      | free => exact False.elim (none ⟨_,m,e⟩)
    cases hj.symm.trans (h j a)
  by_cases haveOne : ∃ j, r' j=white ∧ ¬ paid Q q j
  · obtain ⟨j,b,e⟩ := haveOne
    obtain ⟨f,y,m,l⟩ := missing j b e
    let s (u : X) := if u=y then white else q u
    have add : Extra q s := by
      intro z
      by_cases d : z=y
      · subst z; exact .inr ⟨l,by simp [s]⟩
      exact .inl (by simp [s,d])
    have fix (z : X) (n : New q s z) : z=y := by
      apply Classical.byContradiction
      intro d
      have e : s z=q z := by simp [s,d]
      cases n.1.symm.trans (e.symm.trans n.2)
    refine ⟨s,add,fun z v p u => (fix _ p).trans (fix _ u).symm,?_,?_⟩
    · intro v a
      apply h
      intro z g
      rcases add z with t|t
      · exact t.symm.trans (a z g)
      cases t.2.symm.trans (a z g)
    intro v a
    by_cases pr : paid Q q v
    · obtain ⟨z,g,k⟩ := pr
      exact ⟨z,g,(add z).elim (fun t => t.trans k) (fun t => t.2)⟩
    have vj := w.unique v j (missing v a pr).1 f
    exact ⟨y,vj.symm ▸ m,by simp [s]⟩
  refine ⟨q,fun _ => .inl rfl,?_,h,?_⟩
  · rintro _ _ ⟨k,d⟩
    cases k.symm.trans d
  intro j m
  exact Classical.byContradiction (fun u => haveOne ⟨j,m,u⟩)

theorem extend (t : Turn p x q) (idle : ∀ j, ¬New p q j)
    (e : Extra q s) (u : ∀ j k, New q s j → New q s k → j=k) :
    Turn p x s := by
  have fix (y) (n : y≠x) : q y=p y := (t.rest y n).resolve_right (idle y)
  have blackX : s x=black := by
    rcases e x with z|z
    · exact z.trans t.attack
    cases t.attack.symm.trans z.1
  have fresh (y) (m : New p s y) : New q s y := by
    have n : y≠x := by intro f; subst y; cases m.2.symm.trans blackX
    exact ⟨(fix y n).trans m.1,m.2⟩
  refine ⟨t.legal,blackX,?_,fun _ _ a b => u _ _ (fresh _ a) (fresh _ b)⟩
  intro y n
  exact (e y).imp (fun z => z.trans (fix _ n)) (fun z => ⟨(fix _ n).symm.trans z.1,z.2⟩)

theorem liftDefense (f : Supply Q bad I) (L : List Y → Prop) (d : Defends (loss L)) :
    Defends (fun p => bad p ∨ lifted Q L p) := by
  classical
  obtain ⟨J,a⟩ := d
  let K (p : Board X) := I p ∧ ∃ r, J r ∧ joined Q p r
  refine ⟨K,⟨f.empty,_,a.empty,?_,?_⟩,?_,?_⟩
  · intro i m
    obtain ⟨y,h⟩ := f.nonempty i
    cases m y h
  · intro i e
    contradiction
  · rintro p ⟨hp,r,j,b⟩ (u|⟨g,l,h⟩)
    · exact f.safe _ hp u
    exact a.safe _ j ⟨_,l,fun i hi => b.1 i (h i hi)⟩
  rintro p ⟨hp,r,j,b⟩ x k
  obtain ⟨q,v,t,z⟩ := f.play _ hp x k
  have old (i) (m : r i=white) := keepsWhite t (b.2 i m)
  by_cases due : ∃ i, dark Q q i ∧ r i≠black
  · obtain ⟨i,m,n⟩ := due
    have xmem : Q i x := Classical.byContradiction (fun y => n (b.1 i (darkBefore t m y)))
    have legal : r i=free := by
      cases h : r i with
      | free => rfl
      | black => contradiction
      | white =>
        obtain ⟨y,g,l⟩ := old i h
        cases l.symm.trans (m y g)
    obtain ⟨w,jw,u⟩ := a.play _ j i legal
    have subs (l) (hl : dark Q q l) : w l=black := by
      by_cases e : l=i
      · exact e.symm ▸ u.attack
      have rj := b.1 l (darkBefore t hl (fun el => e (f.distinct _ _ _ el xmem)))
      rcases u.rest l e with y|y
      · exact y.trans rj
      cases rj.symm.trans y.1
    obtain ⟨s,es,un,fr⟩ := implement q u subs old
    exact ⟨s,⟨f.extra _ _ v es,w,jw,fr⟩,extend t (z i xmem m) es un⟩
  exact ⟨q,⟨v,r,j,fun i m => Classical.byContradiction (fun n => due ⟨i,m,n⟩),old⟩,t⟩

#print axioms liftDefense
end Threats.PortLift

