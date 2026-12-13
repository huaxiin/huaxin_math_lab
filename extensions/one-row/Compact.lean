import Relay
/- Compactness for local safety games. No topology or filters are needed.
   A single round has one black move and at most one white reply. -/
open Relay Relay.Mark
namespace LocalCompact
variable {X : Type}

def viable (A : Board X → Prop) (p : Board X) : Prop :=
  ∃ I, Closed A I ∧ I p

theorem weaker {A B : Board X → Prop} {p : Board X} (h : ∀ q, A q → B q)
    (b : viable B p) : viable A p := by
  obtain ⟨I,t,u⟩ := b
  exact ⟨I,⟨t.empty,fun q hq v => t.safe q hq (h q v),t.play⟩,u⟩

def supported (S : List X) (A : Board X → Prop) : Prop :=
  ∀ p q : Board X, (∀ i ∈ S, p i=q i) → A p → A q

/-- Outside a finite test its board can be completed arbitrarily. -/
theorem agree {S : List X} {A : Board X → Prop} (loc : supported S A)
    {p q : Board X} (v : viable A q) (eq : ∀ i ∈ S, p i=q i) : viable A p := by
  classical
  obtain ⟨I,c,h⟩ := v
  let J := fun a : Board X => ∃ b, I b ∧ ∀ i ∈ S, a i=b i
  refine ⟨J,⟨⟨_,c.empty,fun _ _ => rfl⟩,?_,?_⟩,q,h,eq⟩
  · rintro a ⟨b,hb,l⟩ z
    exact c.safe b hb (loc a b l z)
  rintro a ⟨b,hb,l⟩ x hx
  by_cases u : x ∈ S
  · obtain ⟨t,ht,m⟩ := c.play b hb x ((l x u).symm.trans hx)
    let y := fun i => if i ∈ S then t i else a i
    have move (j : X) (e : New a y j) : New b t j := by
      by_cases jS : j ∈ S
      · simpa only [New,y,ite_eq_left jS,l j jS] using e
      have z := e.2
      simp only [y,ite_eq_right jS,e.1] at z
      contradiction
    refine ⟨y,⟨t,ht,fun i hi => ite_eq_left hi⟩,hx,by simp [y,u,m.attack],?_,?_⟩
    · intro i hi
      by_cases iS : i ∈ S
      · simpa only [New,y,ite_eq_left iS,l i iS] using m.rest i hi
      exact .inl (ite_eq_right iS)
    exact fun i j e f => m.unique i j (move i e) (move j f)
  let z := fun i => if i=x then black else a i
  refine ⟨z,⟨b,hb,?_⟩,hx,by simp [z],fun i e => .inl (ite_eq_right e),?_⟩
  · intro i hi
    exact (ite_eq_right (show i ≠ x from fun e => u (e ▸ hi))).trans (l i hi)
  intro i j e _
  have v := e.2
  by_cases a : i=x <;> simp [z,a,e.1] at v

variable (risk : List X → Board X → Prop)
def viableAll (p : Board X) := ∀ S, viable (risk S) p

theorem combine
    (mono : ∀ (S T : List X), S ⊆ T → ∀ p, risk S p → risk T p)
    (loc : ∀ S, supported S (risk S))
    (all : ∀ S, Defends (risk S)) :
    Defends (fun p => ∃ S, risk S p) := by
  classical
  refine ⟨viableAll risk,?_,?_,?_⟩
  · intro S
    obtain ⟨I,c⟩ := all S
    exact ⟨I,c,c.empty⟩
  · rintro p hp ⟨S,z⟩
    obtain ⟨I,c,h⟩ := hp S
    exact c.safe p h z
  intro p hp x hx
  let pass : Board X := fun i => if i=x then black else p i
  have tp : Turn p x pass := by
    refine ⟨hx,by simp [pass],fun i hi => .inl (ite_eq_right hi),?_⟩
    intro i _ h _
    have z := h.2
    by_cases e : i=x <;> simp [pass,e,h.1] at z
  by_cases good : viableAll risk pass
  · exact ⟨pass,good,tp⟩
  have witness : ∃ S, ¬ viable (risk S) pass :=
    Classical.byContradiction fun h => good fun S =>
      Classical.byContradiction fun u => h ⟨S,u⟩
  obtain ⟨S,hs⟩ := witness
  let play : X → Board X := fun w i => if i=w then white else pass i
  -- Assume there is no global move. Finitely many candidate replies
  -- on S then have a common finite obstruction T.
  apply Classical.byContradiction
  intro fail
  have bad (l : List X) : ∃ T : List X, S ⊆ T ∧
      ∀ w ∈ l, Turn p x (play w) → ¬ viable (risk T) (play w) := by
    induction l with
    | nil => exact ⟨S,fun _ h => h,by simp⟩
    | cons y ys ih =>
      obtain ⟨U,sub,hU⟩ := ih
      by_cases ty : Turn p x (play y)
      · have no : ¬viableAll risk (play y) := fun c => fail ⟨_,c,ty⟩
        have one : ∃ V, ¬ viable (risk V) (play y) :=
          Classical.byContradiction fun h => no fun V =>
            Classical.byContradiction fun u => h ⟨V,u⟩
        obtain ⟨V,hV⟩ := one
        have a : U ⊆ U++V := fun _ u => List.mem_append.mpr (.inl u)
        have b : V ⊆ U++V := fun _ u => List.mem_append.mpr (.inr u)
        refine ⟨U++V,fun _ h => a (sub h),?_⟩
        intro w hw tw h
        rcases List.mem_cons.mp hw with rfl|e
        · exact hV (weaker (mono _ _ b) h)
        exact hU w e tw (weaker (mono _ _ a) h)
      · refine ⟨U,sub,?_⟩
        intro w hw tw
        rcases List.mem_cons.mp hw with rfl|e
        · exact False.elim (ty tw)
        exact hU w e tw
  obtain ⟨T,sub,hT⟩ := bad S
  obtain ⟨I,c,ip⟩ := hp T
  obtain ⟨q,iq,hq⟩ := c.play p ip x hx
  have vq : viable (risk T) q := ⟨I,c,iq⟩
  by_cases nw : ∃ w ∈ S, New p q w
  · obtain ⟨w,hw,new⟩ := nw
    have e : play w = q := by
      funext i
      by_cases iw : i=w
      · subst i
        simp [play,new.2]
      by_cases ix : i=x
      · subst i
        simp [play,pass,iw,hq.attack]
      rcases hq.rest i ix with r|s
      · simp [play,pass,iw,ix,r]
      exact False.elim (iw (hq.unique i w s new))
    exact hT w hw (e.symm ▸ hq) (e.symm ▸ vq)
  apply hs
  apply agree (loc S) (weaker (mono S T sub) vq)
  intro i hi
  by_cases e : i=x
  · subst i
    simp [pass,hq.attack]
  rcases hq.rest i e with r|s
  · simp [pass,e,r]
  exact False.elim (nw ⟨i,hi,s⟩)

#print axioms combine
end LocalCompact


