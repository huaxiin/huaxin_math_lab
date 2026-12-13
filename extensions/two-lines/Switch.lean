import PortLift
import Six
open Relay Relay.Mark
namespace Threats.Switch
open Rules E PortLift

/-- The labels a,b,c,d,e,f are a,b,z,u,v,w in the text. -/
def reserve : List (Rule E) :=
  [⟨[e],[a,b,c]⟩,
   ⟨[c],[a,b,e]⟩,
   ⟨[e],[a,b,f]⟩,
   ⟨[f],[a,b]⟩,
   ⟨[b],[a]⟩,
   ⟨[d],[a,c]⟩,
   ⟨[c],[a,d]⟩,
   ⟨[e,f],[a]⟩,
   ⟨[a],[b]⟩,
   ⟨[a,f],[e]⟩,
   ⟨[a,e],[f]⟩,
   ⟨[d,f],[b,c,e]⟩,
   ⟨[d,e],[b,c]⟩,
   ⟨[e,f],[b,c]⟩,
   ⟨[c,f],[b,e]⟩,
   ⟨[c,e],[b]⟩,
   ⟨[b,d],[c,e]⟩,
   ⟨[b,e],[c]⟩,
   ⟨[b,c],[e]⟩]

def goals : List (List E) := [[a,b],[a,c,d],[b,c,e],[a,e,f]]
def port (i : Bool) : List E := if i then [b,f] else [c,d]

def due (q : Board E) (x : E) : Bool :=
  [false,true].any fun i => decide (x ∈ port i) && (port i).all (fun y => q y == black)

def trial (p : Board E) : Bool :=
  !valid reserve p ||
   (goals.all (fun g => g.any fun i => p i != black) &&
    allE.all fun x => p x != free ||
      (none :: allE.map some).any fun w =>
        allowed p x w && valid reserve (afterReply p x w) &&
        (!due (afterReply p x w) x || w.isNone))

def panel (z : Mark) := all3 fun v => all3 fun w => all3 fun x => all3 fun y => all3 fun t =>
  trial (pack z v w x y t)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3800000 in
theorem panel0 : panel free := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3800000 in
theorem panel1 : panel black := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3800000 in
theorem panel2 : panel white := by decide +kernel

theorem checked (p : Board E) : trial p := by
  have k : panel (p a) := by cases p a; exact panel0; exact panel1; exact panel2
  unfold panel at k
  have t := mark (mark (mark (mark (mark k (p b)) (p c)) (p d)) (p e)) (p f)
  have eq : pack (p a) (p b) (p c) (p d) (p e) (p f) = p := by
    funext i; cases i <;> rfl
  rw [eq] at t
  exact t

theorem localSafe (p : Board E) (h : valid reserve p)
    (g) (m : g ∈ goals) (full : ∀ i ∈ g, p i=black) : False := by
  have r := checked p
  simp only [trial,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at r
  obtain ⟨i,k,v⟩ := List.any_eq_true.mp (r.1 g m)
  simp [full _ k] at v

theorem localStep (p : Board E) (h : valid reserve p) (x : E) (g : p x=free) :
    ∃ q, valid reserve q ∧ Turn p x q ∧
      (∀ i, x ∈ port i → (∀ y ∈ port i, q y=black) → ∀ j, ¬New p q j) := by
  have r := checked p
  simp only [trial,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at r
  have c := r.2 x (by cases x <;> simp [allE])
  simp only [g,bne_self_eq_false,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at c
  obtain ⟨w,_,⟨k,v⟩,b⟩ := c
  refine ⟨_,v,turnTest p x g w k,?_⟩
  intro i mem all j n
  have yes : due (afterReply p x w) x := by
    apply List.any_eq_true.mpr
    refine ⟨i,by cases i <;> simp,?_⟩
    simp only [decide_eq_true mem,Bool.true_and]
    exact List.all_eq_true.mpr (fun y m => by simp [all y m])
  have ew : w=none := by simpa [yes] using b
  subst w
  have t := n.2
  by_cases eq : j=x <;> simp [afterReply,eq,n.1] at t

theorem bonus (p q : Board E) (h : valid reserve p) (e : Extra p q) :
    valid reserve q := by
  apply (validSpec _ _).mpr
  intro t d m
  apply (validSpec _ _).mp h t d
  intro i u
  rcases e i with a|a
  · simpa [a] using m _ u
  exact False.elim ((m i u).1 a.2)

#print axioms localStep
#print axioms localSafe
end Threats.Switch

