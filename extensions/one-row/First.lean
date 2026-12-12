import Relay

/- From winning finite component games to winning larger games.
   Nat labels outside the listed targets can be played at will.
   The only assumption about the certificates is their game meaning. -/
namespace StripBook
open Relay Relay.Mark

def Fits (f : Y → Option X) (p : Board X) (q : Board Y) : Prop :=
  ∀ i j, f i = some j → q i = p j

def PartialInj (f : Y → Option X) : Prop :=
  ∀ i k j, f i = some j → f k = some j → i = k

theorem pull {A : Board X → Prop} {B : Board Y → Prop}
    (f : Y → Option X) (inj : PartialInj f)
    (cover : ∀ p q, Fits f p q → B q → A p) (a : Defends A) : Defends B := by
  classical
  obtain ⟨I,h⟩ := a
  refine ⟨fun q => ∃ p, I p ∧ Fits f p q,?_,?_,?_⟩
  · exact ⟨_,h.empty,fun _ _ _ => rfl⟩
  · rintro q ⟨p,hp,k⟩ b
    exact h.safe _ hp (cover p q k b)
  rintro q ⟨p,hp,k⟩ i e
  cases fi : f i with
  | none =>
    let r := fun t => if t=i then black else q t
    have same : ∀ t, t ≠ i → r t = q t := fun t ne => ite_eq_right ne
    refine ⟨r,⟨p,hp,?_⟩,e,by simp [r],fun t ne => .inl (same t ne),?_⟩
    · intro t j fj
      have ne : t ≠ i := by intro g; subst t; simp [fi] at fj
      exact (same t ne).trans (k _ _ fj)
    · intro t u ht hu
      have y := ht.2
      by_cases z : t = i <;> simp [r,z,ht.1] at y
  | some j =>
    obtain ⟨p',hp',step⟩ := h.play p hp j ((k i j fi).symm.trans e)
    let r := fun t => match f t with
      | none => q t
      | some l => p' l
    have same : Fits f p' r := by
      intro t l hl
      simp [r,hl]
    have source : ∀ t, New q r t → ∃ l, f t = some l ∧ New p p' l := by
      rintro t ⟨a,b⟩
      cases e' : f t with
      | none => simp [r,e',a] at b
      | some l => exact ⟨l,rfl,(k _ _ e').symm.trans a,(same _ _ e').symm.trans b⟩
    refine ⟨r,⟨p',hp',same⟩,e,(same i j fi).trans step.attack,?_,?_⟩
    · intro t ne
      cases ft : f t with
      | none => exact .inl (by simp [r,ft])
      | some l =>
        have u : l ≠ j := by intro a; subst l; exact ne (inj t i j ft fi)
        simpa only [New,same t l ft,k t l ft] using step.rest l u
    · intro t u a b
      obtain ⟨l,fl,hl⟩ := source t a
      obtain ⟨m,fm,hm⟩ := source u b
      rw [step.unique l m hl hm] at fl
      exact inj t u m fl fm

abbrev Family := List (List Nat)
def held (g : List Nat) (p : Board Nat) := ∀ i ∈ g, p i = black
def bad (F : Family) (p : Board Nat) := ∃ g ∈ F, held g p
def Wins (F : Family) := Defends (bad F)

def residual (F : Family) (x w : Nat) : Family :=
  (F.filter fun e => !(e.contains w)).map (fun e => e.filter (· != x))

def place (x w : Nat) (q : Board Nat) : Board Nat :=
  fun i => if i=x then black else if i=w then white else q i

def continuation (F : Family) (p : Board Nat) : Prop :=
  ∃ x w I q, Closed (bad (residual F x w)) I ∧ I q ∧ p = place x w q ∧ x ≠ w

theorem firstMove (F : Family) (ne : ∀ e ∈ F, e ≠ [])
    (next : ∀ x ∈ F.flatten, ∃ w, x ≠ w ∧ Wins (residual F x w)) : Wins F := by
  classical
  let first : Board Nat → Prop := fun p => p = (fun _ => free) ∨ continuation F p
  -- For irrelevant labels the virtual game admits extra black stones.
  let shadow : Board Nat → Prop := fun p => ∃ q, first q ∧ ∀ i ∈ F.flatten, p i = q i
  refine ⟨shadow,⟨_,.inl rfl,fun _ _ => rfl⟩,?_,?_⟩
  · rintro p ⟨q,fq,hq⟩ b
    have v : bad F q := by
      obtain ⟨e,he,u⟩ := b
      exact ⟨e,he,fun i hi => (hq i (List.mem_flatten.mpr ⟨e,he,hi⟩)).symm.trans (u i hi)⟩
    obtain ⟨e,he,u⟩ := v
    rcases fq with eq | ⟨x,w,I,r,c,ir,eq,nw⟩
    · subst q
      cases e with
      | nil => exact ne [] he rfl
      | cons i l => cases u i (by simp)
    · subst q
      have noW : w ∉ e := by
        intro hw
        have a := u w hw
        simp [place,Ne.symm nw] at a
      apply c.safe r ir
      refine ⟨e.filter (· != x), List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [noW]⟩,rfl⟩,?_⟩
      intro i hi
      obtain ⟨ie,ni⟩ := List.mem_filter.mp hi
      have xi : i ≠ x := by simpa using ni
      have wi : i ≠ w := fun t => noW (t ▸ ie)
      simpa [place,xi,wi] using u i ie
  rintro p ⟨q,fq,hq⟩ x hx
  by_cases active : x ∈ F.flatten
  · have qx : q x = free := (hq x active).symm.trans hx
    have visit : ∃ r, first r ∧ Turn q x r := by
      rcases fq with eq | ⟨y,w,I,t,c,it,eq,nw⟩
      · subst q
        obtain ⟨w,nw,I,c⟩ := next x active
        refine ⟨place x w (fun _ => free),.inr ⟨x,w,I,_,c,c.empty,rfl,nw⟩,rfl,by simp [place],?_,?_⟩
        · intro i hi
          by_cases iw : i=w
          · exact .inr ⟨rfl,by simp [place,iw,Ne.symm nw]⟩
          · exact .inl (by simp [place,hi,iw])
        · intro i j a b
          have oblig : ∀ k, place x w (fun _ => free) k = white → k = w := by
            intro k hk
            by_cases kw : k=w
            · exact kw
            by_cases kx : k=x <;> simp [place,kw,kx] at hk
          exact (oblig i a.2).trans (oblig j b.2).symm
      · subst q
        have nx : x ≠ y := by intro h; subst x; simp [place] at qx
        have wx : x ≠ w := by intro h; subst x; simp [place,nx] at qx
        obtain ⟨s,is',t'⟩ := c.play t it x (by simpa [place,nx,wx] using qx)
        refine ⟨place y w s,.inr ⟨y,w,I,s,c,is',rfl,nw⟩,qx,by simp [place,nx,wx,t'.attack],?_,?_⟩
        · intro i hi
          by_cases a : i=y
          · exact .inl (by simp [place,a])
          by_cases b : i=w
          · exact .inl (by simp [place,b])
          simpa [New,place,a,b] using t'.rest i hi
        · have lift : ∀ i, New (place y w t) (place y w s) i → New t s i := by
            intro i u
            by_cases a : i=y
            · simp [New,place,a] at u
            by_cases b : i=w
            · simp [New,place,Ne.symm nw,b] at u
            simpa [New,place,a,b] using u
          exact fun i j a b => t'.unique i j (lift i a) (lift j b)
    obtain ⟨r,fr,t⟩ := visit
    let s := fun i => if i ∈ F.flatten then r i else p i
    have project : ∀ i, New p s i → New q r i := by
      intro i u
      by_cases a : i ∈ F.flatten
      · simpa only [New,s,ite_eq_left a,hq i a] using u
      · simp only [New,s,ite_eq_right a] at u
        cases u.1.symm.trans u.2
    refine ⟨s,⟨r,fr,fun _ h => ite_eq_left h⟩,hx,by simp only [s,ite_eq_left active,t.attack],?_,?_⟩
    · intro i ne'
      by_cases a : i ∈ F.flatten
      · simpa only [New,s,ite_eq_left a,hq i a] using t.rest i ne'
      · exact .inl (ite_eq_right a)
    · exact fun i j a b => t.unique i j (project i a) (project j b)
  let s := fun i => if i=x then black else p i
  refine ⟨s,⟨q,fq,?_⟩,hx,by simp [s],fun i u => .inl (ite_eq_right u),?_⟩
  · intro i hi
    have ni : i ≠ x := fun t => active (t ▸ hi)
    exact (ite_eq_right ni).trans (hq i hi)
  · intro i j a b
    have u := a.2
    by_cases v : i=x <;> simp [s,v,a.1] at u

#print axioms pull
#print axioms firstMove
end StripBook

