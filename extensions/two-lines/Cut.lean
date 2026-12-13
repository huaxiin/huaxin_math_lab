import Critical
open Relay Relay.Mark
namespace Threats.Intervals
open Correlation
universe u
variable {X : Type u} {L : List X → Prop} {x y : X} {p : Board X}
variable {a b g l r : List X}

/-- Once [x,y] is a target, Black at x forces White at y. -/
def after (L : List X → Prop) (x y : X) (r : List X) :=
  ∃ g, L g ∧ y ∉ g ∧ ∀ i, i ∈ r ↔ i ∈ g ∧ i≠x

theorem cut (d : Defends (loss L)) (n : x≠y)
    (pair : ∀ p : Board X, p x=black → p y=black → loss L p) :
    Defends (loss (after L x y)) := by
  classical
  obtain ⟨I,c⟩ := d
  let patch (p : Board X) (i : X) := if i=x then black else if i=y then white else p i
  have fixX (p) : patch p x=black := by simp [patch]
  have fixY (p) : patch p y=white := by simp [patch,Ne.symm n]
  refine ⟨fun p => I (patch p),?_,?_,?_⟩
  · obtain ⟨p,hp,v⟩ := c.play _ c.empty x rfl
    have z : excludes I x y := fun p hp a b => c.safe p hp (pair _ a b)
    have py := forced c z hp v.attack
    have eq : patch (fun _ => free) = p := by
      funext i
      by_cases u : i=x
      · subst i; exact (fixX (fun _ => free)).trans v.attack.symm
      by_cases j : i=y
      · subst i; exact (fixY (fun _ => free)).trans py.symm
      have keep := (v.rest i u).resolve_right (fun nw => j (v.unique i y nw ⟨rfl,py⟩))
      simp [patch,u,j,keep]
    exact eq.symm ▸ hp
  · rintro p hp ⟨a,⟨g,t,m,f⟩,u⟩
    apply c.safe (patch p) hp
    refine ⟨g,t,?_⟩
    intro i hi
    by_cases r : i=x
    · subst i; exact fixX _
    have w : i≠y := fun e => m (e ▸ hi)
    simpa [patch,r,w] using u i ((f i).mpr ⟨hi,r⟩)
  intro p hp z e
  by_cases f : z=x ∨ z=y
  · let q := fun i => if i=z then black else p i
    have eq : patch q = patch p := by
      funext i
      by_cases r : i=z
      · subst i
        rcases f with h|h <;> subst z <;> simp [patch,Ne.symm n]
      simp [patch,q,r]
    refine ⟨q,eq.symm ▸ hp,e,by simp [q],fun i r => .inl (by simp [q,r]),?_⟩
    intro i j a _
    have b := a.2
    by_cases r : i=z <;> simp [q,r,a.1] at b
  have zx : z≠x := fun h => f (.inl h)
  have zy : z≠y := fun h => f (.inr h)
  obtain ⟨r,hr,t⟩ := c.play (patch p) hp z (by simp [patch,zx,zy,e])
  let q := fun i => if i=x ∨ i=y then p i else r i
  have atX := keeps t x (fixX _)
  have atY := (t.rest y (Ne.symm zy)).resolve_right (fun a => by
    have h := a.1; rw [fixY] at h; contradiction)
  have eq : patch q = r := by
    funext i
    by_cases w : i=x
    · subst i; exact (fixX _).trans atX.symm
    by_cases v : i=y
    · subst i; exact (fixY _).trans (atY.trans (fixY _)).symm
    simp [patch,q,w,v]
  have lift (i) (nw : New p q i) : New (patch p) r i := by
    have g := nw.2
    by_cases ix : i=x
    · subst i; simp [q,nw.1] at g
    by_cases iy : i=y
    · subst i; simp [q,nw.1] at g
    exact ⟨by simp [patch,ix,iy,nw.1],by simpa [q,ix,iy] using g⟩
  refine ⟨q,eq.symm ▸ hr,e,by simp [q,zx,zy,t.attack],?_,
    fun i j a b => t.unique _ _ (lift i a) (lift j b)⟩
  intro i ne
  by_cases ix : i=x
  · exact .inl (by simp [q,ix])
  by_cases iy : i=y
  · exact .inl (by simp [q,iy])
  simpa [New,patch,ix,iy,q] using t.rest i ne

theorem atLeastTwo (d : Defends (loss L)) (k : L g) : 2 ≤ g.length := by
  obtain ⟨I,c⟩ := d
  cases g with
  | nil => exact False.elim (c.safe _ c.empty ⟨_,k,by simp⟩)
  | cons x r =>
    cases r with
    | nil =>
      obtain ⟨p,hp,v⟩ := c.play _ c.empty x rfl
      exact False.elim (c.safe _ hp ⟨_,k,by simp [v.attack]⟩)
    | cons => simp

theorem weaken {K : List X → Prop} (d : Defends (loss L))
    (h : ∀ g, K g → L g) : Defends (loss K) := by
  obtain ⟨I,c⟩ := d
  exact ⟨I,c.empty,fun p hp ⟨g,t,r⟩ => c.safe p hp ⟨g,h _ t,r⟩,c.play⟩

/-- An interval missed by the adjacent pair lies on just one side,
    possibly touching one endpoint. -/
theorem divide (z : g <:+: (l++[x])++(y::r)) :
    (x ∈ g ∧ y ∈ g) ∨ g <:+: (l++[x]) ∨ g <:+: (y::r) := by
  obtain ⟨u,v,t⟩ := z
  rcases List.append_eq_append_iff.mp t with ⟨z,h,_⟩|⟨w,m,n⟩
  · exact .inr (.inl ⟨u,z,h.symm⟩)
  rcases List.append_eq_append_iff.mp m with ⟨s,h,d⟩|⟨s,_,d⟩
  · by_cases e : s=[]
    · subst s
      simp only [List.nil_append] at d
      exact .inr (.inr ⟨[],v,by simp [d,n]⟩)
    by_cases q : w=[]
    · subst w
      simp only [List.append_nil] at d
      exact .inr (.inl ⟨u,[],by simp [d,← h]⟩)
    have ls : x ∈ s := by
      have rev := congrArg List.reverse h
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at rev
      rcases List.append_eq_cons_iff.mp rev.symm with ⟨k,_⟩ | ⟨_,k,_⟩
      · simp [e] at k
      exact List.mem_reverse.mp (by simp [k])
    have rw : y ∈ w := by
      rcases List.append_eq_cons_iff.mp n.symm with ⟨k,_⟩|⟨_,k,_⟩
      · contradiction
      simp [k]
    exact .inl ⟨d.symm ▸ List.mem_append_left w ls,d.symm ▸ List.mem_append_right s rw⟩
  exact .inr (.inr ⟨s,v,by rw [n,d]⟩)

#print axioms cut
#print axioms divide
end Threats.Intervals

