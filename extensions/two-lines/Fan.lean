import Six
open Relay Relay.Mark
namespace Threats.Rules
open E

/-- Write (a,b,c,d,e,f) = (a,b,z,u,v,w).
    The fourth triple avw passes through a, making this a different game. -/
def fan : List (Rule E) :=
  [⟨[a],[b]⟩,⟨[b],[a]⟩] ++
  tri a c d ++ tri b c e ++ tri a e f ++
  [⟨[c],[a,b,d]⟩,⟨[c],[a,b,e]⟩,
   ⟨[d],[a,b,c]⟩,⟨[e],[a,b,c]⟩,⟨[e],[a,b,f]⟩,⟨[f],[a,b,e]⟩,
   ⟨[c,e],[a,d,f]⟩,⟨[d,e],[a,c,f]⟩,
   ⟨[c,f],[a,d,e]⟩,⟨[d,f],[a,c,e]⟩]

def fanRows (u : Mark) := all3 fun v => all3 fun w => all3 fun x => all3 fun y => all3 fun z =>
  check allE fan (pack u v w x y z)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem caseFan0 : fanRows free := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem caseFan1 : fanRows black := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem caseFan2 : fanRows white := by decide +kernel

theorem fanReady : Ready fan := by
  apply ready allE (by intro i;cases i <;> simp [allE]) (by decide +kernel)
  intro p
  have k : fanRows (p a) := by cases p a; exact caseFan0;exact caseFan1;exact caseFan2
  unfold fanRows at k
  have h := mark (mark (mark (mark (mark k (p b)) (p c)) (p d)) (p e)) (p f)
  have r : pack (p a) (p b) (p c) (p d) (p e) (p f) = p := by
    funext i; cases i <;> rfl
  rw [r] at h
  exact h


#print axioms fanReady
end Threats.Rules

