import PinEnd
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x y z : Square} {g : List Square}

def right : Table where
  tip := east
  arm := fun _ => .hori
  step := by
    intro x
    refine ⟨?_,by dsimp [east];omega⟩
    intro e
    have t := congrArg Prod.fst e
    dsimp [east] at t
    omega
  inline := fun _ => rfl

def horizontal (S : Square → Prop) := ∀ i, S i → S (east i)

theorem ok (v : horizontal S) (pure : Bool) : allows S right pure := by
  refine ⟨v,?_⟩
  intro _ x _ y _ e h
  simp only [right,east,Prod.mk.injEq] at h
  exact e (by apply Prod.ext <;> omega)

def rows (q : Board Square) :=
  ∀ i, q i=black → ∃ j, i.2=j.2 ∧ q j=white

def marked (q : Board Square) := ∃ i, q i=black ∧ q (east i)=white

theorem retainMark (k : marked q) (u : Turn q x r) : marked r := by
  obtain ⟨i,c,e⟩ := k
  exact ⟨i,keeps u _ c,whiteKept u e⟩

theorem extendRows (w : rows q) (u : Turn q x r)
    (j : ∃ y : Square, x.2=y.2 ∧ r y=white) : rows r := by
  intro i e
  by_cases l : i=x
  · subst i;exact j
  obtain ⟨y,k,v⟩ := w i (was u e l)
  exact ⟨y,k,whiteKept u v⟩

theorem takeEast (v : horizontal S) (k : rows q) (s : S x) (f : q x=free)
    (pure : Bool) (t : Nat) :
    ∃ r, Turn q x r ∧ here S q r ∧ obeys right pure t q x r ∧ rows r := by
  by_cases h : ∃ i : Square, x.2=i.2 ∧ q i=white
  · obtain ⟨i,e,j⟩ := h
    obtain ⟨u,w⟩ := pass S f
    refine ⟨_,u,w,?_,extendRows k u ⟨i,e,whiteKept u j⟩⟩
    exact fun _ m => ((m i e).1 j).elim
  have y : q (east x)=free := by
    cases l : q (east x) with
    | free => rfl
    | white => exact (h ⟨east x,rfl,l⟩).elim
    | black =>
      obtain ⟨i,e,c⟩ := k _ l
      exact (h ⟨i,e,c⟩).elim
  obtain ⟨r,u,m,j⟩ := put S f (v _ s) (Ne.symm (right.step x).1) y
  exact ⟨r,u,m,fun _ _ => j,extendRows k u ⟨east x,rfl,j.2⟩⟩

theorem first {m : Nat} (v : horizontal S)
    (a : Race S right pure (m+1) t (fun _ => free)) :
    ∃ q, small q 1 ∧ rows q ∧ marked q ∧ Race S right pure m (t-1) q := by
  have w : small (fun _ => free) 0 := ⟨[],by simp⟩
  have k : rows (fun _ => free) := by simp [rows]
  cases a with
  | won g => exact (noLoss _ w (by decide) g).elim
  | go x s f j =>
    obtain ⟨r,u,h,y⟩ := put (q:=fun _ => free) (x:=x) S f (v _ s) (Ne.symm (right.step x).1) rfl
    exact ⟨r,add w u,extendRows k u ⟨east x,rfl,y.2⟩,⟨x,u.attack,y.2⟩,j _ u h (fun _ _ => y)⟩

theorem advance {m : Nat} (v : horizontal S)
    (w : small q n) (l : n<7) (k : rows q) (a : marked q)
    (b : Race S right pure (m+1) t q) :
    ∃ r, small r (n+1) ∧ rows r ∧ marked r ∧ pair r ∧ Race S right pure m (t-1) r := by
  cases b with
  | won g => exact (noLoss _ w l g).elim
  | go x s f j =>
    obtain ⟨r,u,h,z,y⟩ := takeEast v k s f pure t
    refine ⟨r,add w u,y,retainMark a u,?_,j r u h z⟩
    obtain ⟨i,c,_⟩ := a
    refine ⟨i,x,keeps u _ c,u.attack,?_⟩
    intro m
    subst i
    cases c.symm.trans f

theorem four (v : horizontal S) (a : deadline S pure t) :
    ∃ q, small q 4 ∧ rows q ∧ marked q ∧ pair q ∧ Race S right pure 3 (t-4) q := by
  obtain ⟨q,w,k,y,b⟩ := first v (a right (ok v pure))
  obtain ⟨r,s,l,z,_,c⟩ := advance v w (by decide) k y b
  obtain ⟨j,h,g,e,_,d⟩ := advance v s (by decide) l z c
  have x := advance v h (by decide) g e d
  rw [show t-4=t-1-1-1-1 by omega]
  exact x

theorem lower5 (v : horizontal S) (pure : Bool) (k : Nat) (l : k<5) :
    ¬deadline S pure k := by
  intro a
  obtain ⟨q,w,_,_,m,b⟩ := four v a
  rw [show k-4=0 by omega] at b
  exact avoid w m b

theorem lower6 (pure : Bool) (k : Nat) (l : k<6) :
    ¬deadline (strip 7) pure k := by
  intro a
  have v : horizontal (strip 7) := fun _ s => s
  obtain ⟨q,w,g,e,_,b⟩ := four v a
  obtain ⟨r,j,_,⟨z,c,f⟩,m,d⟩ := advance v w (by decide) g e b
  rw [show k-4-1=0 by omega] at d
  exact finish j (stripLone m c f) d

theorem planeFive (pure : Bool) : exactAt (fun _ => True) pure 5 :=
  ⟨upper5 0 0 (fun _ _ => trivial) pure,lower5 (fun _ _ => trivial) pure⟩

theorem stripFive {h : Int} (v : 8≤h) (pure : Bool) : exactAt (strip h) pure 5 :=
  ⟨upper5 0 0 (by intro i k;unfold region at k;unfold strip;omega) pure,
   lower5 (fun _ s => s) pure⟩

theorem stripSix (pure : Bool) : exactAt (strip 7) pure 6 :=
  ⟨upper6 pure,lower6 pure⟩

#print axioms planeFive
#print axioms stripFive
#print axioms stripSix
end Threats.Speed

