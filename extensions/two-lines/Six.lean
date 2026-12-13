import Rules
open Relay Relay.Mark
namespace Threats.Rules
variable {X : Type} [DecidableEq X]

def afterReply (p : Board X) (x : X) (w : Option X) (i : X) :=
  if i=x then black else if some i=w then white else p i

def allowed (p : Board X) (x : X) (w : Option X) :=
  match w with
  | none => true
  | some y => (x != y && p y == free)

def check (xs : List X) (rs : List (Rule X)) (p : Board X) :=
  !valid rs p || xs.all fun x => p x != free ||
     (none :: xs.map some).any fun w => allowed p x w && valid rs (afterReply p x w)

theorem turnTest (p : Board X) (x : X) (e : p x=free) (w : Option X)
    (h : allowed p x w) : Turn p x (afterReply p x w) := by
  have changed (i) (m : New p (afterReply p x w) i) : some i=w := by
    have f := m.2
    apply Classical.byContradiction
    intro no
    by_cases r : i=x <;> simp [afterReply,no,r,m.1] at f
  refine ⟨e,by simp [afterReply],?_,?_⟩
  · intro i n
    by_cases z : some i=w
    · subst w
      simp [allowed] at h
      exact .inr ⟨h.2,by simp [afterReply,n]⟩
    exact .inl (by simp [afterReply,n,z])
  exact fun i j a b => Option.some.inj ((changed _ a).trans (changed _ b).symm)

theorem ready {rs : List (Rule X)} (xs : List X) (h : ∀ i, i ∈ xs)
    (e : valid rs (fun _ => free)) (a : ∀ p, check xs rs p) : Ready rs := by
  refine ⟨e,?_⟩
  intro p v x t
  have m := a p
  simp only [check,v,Bool.not_true,Bool.false_or,List.all_eq_true] at m
  have r := m x (h x)
  simp only [t,bne_self_eq_false,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at r
  obtain ⟨w,_,k,d⟩ := r
  exact ⟨_,d,turnTest _ _ t _ k⟩

def all3 (f : Mark → Bool) := f free && f black && f white
theorem mark {f : Mark → Bool} (h : all3 f) (m : Mark) : f m := by
  simp [all3] at h
  cases m with
  | free => exact h.1.1
  | black => exact h.1.2
  | white => exact h.2

def doubleRules : List (Rule Bool) := [⟨[false],[true]⟩,⟨[true],[false]⟩]
theorem doubleReady : Ready doubleRules := by
  apply ready [false,true] (by intro i; cases i <;> simp) (by decide)
  intro p
  have k : all3 fun a => all3 fun b =>
      check [false,true] doubleRules (fun i => if i then b else a) := by decide +kernel
  have h := mark (mark k (p false)) (p true)
  have e : (fun i : Bool => if i then p true else p false) = p := by
    funext i; cases i <;> rfl
  rw [e] at h
  exact h

/-- The six edges AB, AC, AD, BC, BD, CD, in opposite pairs (a,f), (b,e), (c,d). -/
inductive E | a | b | c | d | e | f
  deriving DecidableEq
open E

def allE := [a,b,c,d,e,f]
def tri (x y z : E) : List (Rule E) :=
  [⟨[x,y],[z]⟩,⟨[x,z],[y]⟩,⟨[y,z],[x]⟩]
def fourOfFive (w x y z v : E) : List (Rule E) :=
  [⟨[x],[w,y,z,v]⟩,⟨[y],[w,x,z,v]⟩,⟨[z],[w,x,y,v]⟩,⟨[v],[w,x,y,z]⟩]

/-- On each live star, at most one black cell.  If just one white
    cell is present, only its opposite may be black. -/
def six : List (Rule E) :=
  tri a b c ++ tri a d e ++ tri b d f ++ tri c e f ++
  fourOfFive f b c d e ++ fourOfFive e a c d f ++ fourOfFive d a b e f ++
  fourOfFive c a b e f ++ fourOfFive b a c d f ++ fourOfFive a b c d e

def pack (u v w x y z : Mark) : Board E
  | a => u
  | b => v
  | c => w
  | d => x
  | e => y
  | f => z

def rows (u : Mark) := all3 fun v => all3 fun w => all3 fun x => all3 fun y => all3 fun z =>
  check allE six (pack u v w x y z)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem part0 : rows free := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem part1 : rows black := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem part2 : rows white := by decide +kernel

theorem sixReady : Ready six := by
  apply ready allE (by intro i;cases i <;> simp [allE]) (by decide +kernel)
  intro p
  have k : rows (p a) := by cases p a; exact part0;exact part1;exact part2
  unfold rows at k
  have h := mark (mark (mark (mark (mark k (p b)) (p c)) (p d)) (p e)) (p f)
  have r : pack (p a) (p b) (p c) (p d) (p e) (p f) = p := by
    funext i; cases i <;> rfl
  rw [r] at h
  exact h

#print axioms doubleReady
#print axioms sixReady
end Threats.Rules

