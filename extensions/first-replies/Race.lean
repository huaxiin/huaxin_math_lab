import FiveMoves
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x : Square}

/-- Every goal must be a true seven entirely in the arena. -/
def targets (S : Square → Prop) (g : List Square) :=
  lines g ∧ ∀ x ∈ g, S x

def here (S : Square → Prop) (q r : Board Square) :=
  ∀ i, New q r i → S i

def obeys (p : Table) (pure : Bool) (t : Nat) (q : Board Square)
    (x : Square) (r : Board Square) :=
  0<t → quiet p pure x q → New q r (p.tip x)

/-- Black has n moves in which to make seven. White need respect
    the proposed replies for only the first t of them. If no legal
    response obeys the rule then a departure has been forced. -/
inductive Race (S : Square → Prop) (p : Table) (pure : Bool) :
    Nat → Nat → Board Square → Prop where
  | won {n t : Nat} {q : Board Square} : loss (targets S) q → Race S p pure n t q
  | go {n t : Nat} {q : Board Square} (x : Square) (w : S x) (f : q x=free)
      (v : ∀ r, Turn q x r → here S q r → obeys p pure t q x r →
        Race S p pure n (t-1) r) : Race S p pure (n+1) t q

def allows (S : Square → Prop) (p : Table) (pure : Bool) :=
  (∀ x, S x → S (p.tip x)) ∧
    (pure=true → ∀ x, S x → ∀ y, S y → x≠y → p.tip x ≠ p.tip y)

def deadline (S : Square → Prop) (pure : Bool) (t : Nat) :=
  ∀ p, allows S p pure → Race S p pure 7 t (fun _ => free)

def exactAt (S : Square → Prop) (pure : Bool) (t : Nat) :=
  deadline S pure t ∧ ∀ k, k<t → ¬deadline S pure k

def strip (h : Int) (x : Square) := 0≤x.2 ∧ x.2<h

theorem two {a b : Int} (w : ∀ x, region a b x → S x)
    (y : winTwo a b q) (p : Table) (pure : Bool) (n t : Nat) :
    Race S p pure (n+2) t q := by
  obtain ⟨x,g,f,e⟩ := y
  apply Race.go x (w _ g) f
  intro r u _ _
  obtain ⟨z,m,i,h⟩ := e _ u
  apply Race.go z (w _ m) i
  intro s l _ _
  obtain ⟨G,⟨b,c⟩,e⟩ := h _ l
  exact .won ⟨G,⟨b,fun j k => w _ (c _ k)⟩,e⟩

theorem beforeFive {a b : Int} {G : List Square} (w : ∀ x, region a b x → S x)
    (v : Challenge p pure a b G n q) : Race S p pure (n+2) n q := by
  induction v with
  | done v => exact two w v _ _ _ _
  | go x h f _ ih =>
    apply Race.go x (w _ h) f
    intro r u _ obey
    exact ih r u (fun e => e.2.2 (obey (by omega) e.2.1))

theorem upper5 (a b : Int) (w : ∀ x, region a b x → S x) (pure : Bool) :
    deadline S pure 5 := by
  intro p ok
  have k (x) (m : x ∈ box a b) : S x := by
    apply w
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp g
    unfold region;dsimp;omega
  obtain ⟨i,_,_,z⟩ := forceFive p a b pure
    (fun y x m t u => ok.2 y x (k _ m) t (k _ u)) [] (by decide)
  exact beforeFive w z

theorem beforeSix {G : List Square} {d : Dir}
    (b : targets S G) (w : ∀ x, S x → S (p.tip x))
    (v : Press p pure G d n q) : Race S p pure (n+1) n q := by
  induction v with
  | last v =>
    obtain ⟨z,m,f,k,_⟩ := v
    apply Race.go z (b.2 _ m) f
    intro r l _ _
    apply Race.won
    refine ⟨G,b,?_⟩
    intro i u
    by_cases y : i=z
    · subst i; exact l.attack
    exact keeps l _ (k _ u y)
  | strike x g f _ ih =>
    have s : S x := by
      rcases g with a|⟨i,a,rfl⟩
      · exact b.2 _ a
      exact w i (b.2 i a)
    apply Race.go x s f
    intro r t _ obey
    exact ih r t (fun e => e.2.2 (obey (by omega) e.2.1))

theorem upper6 (pure : Bool) : deadline (strip 7) pure 6 := by
  intro p ok
  have k (x) (m : x ∈ rect 0 0) : strip 7 x := by
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp m
    unfold strip;dsimp;omega
  obtain ⟨i,h,_,y,t⟩ := forceSix p 0 0 pure
    (fun v x m z u => ok.2 v x (k _ m) z (k _ u)) [] (by decide)
  exact beforeSix ⟨y,fun x u => k x (inRect 0 0 i h x u)⟩ ok.1 t

#print axioms upper5
#print axioms upper6
end Threats.Speed

