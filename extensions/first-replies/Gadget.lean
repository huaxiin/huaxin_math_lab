import Six
open Relay Relay.Mark
namespace Threats.Rules
open E

/-- Write (a,b,c,d,e,f) = (a,b,z,u,v,w).
    The four actual targets are ab, azu, bzv and uvw. -/
def hook : List (Rule E) :=
  [⟨[a],[b]⟩,⟨[b],[a]⟩] ++
  tri a c d ++ tri b c e ++
  [⟨[d,e],[f]⟩,⟨[f],[d,e]⟩,
   ⟨[c],[a,b,d]⟩,⟨[c],[a,b,e]⟩,
   ⟨[d],[a,b,c]⟩,⟨[e],[a,b,c]⟩,
   ⟨[b,d],[c,e,f]⟩,⟨[c,d],[b,e,f]⟩,
   ⟨[a,e],[c,d,f]⟩,⟨[c,e],[a,d,f]⟩]

def hookRows (u : Mark) := all3 fun v => all3 fun w => all3 fun x => all3 fun y => all3 fun z =>
  check allE hook (pack u v w x y z)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem caseHook0 : hookRows free := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem caseHook1 : hookRows black := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem caseHook2 : hookRows white := by decide +kernel

theorem hookReady : Ready hook := by
  apply ready allE (by intro i;cases i <;> simp [allE]) (by decide +kernel)
  intro p
  have k : hookRows (p a) := by cases p a; exact caseHook0;exact caseHook1;exact caseHook2
  unfold hookRows at k
  have h := mark (mark (mark (mark (mark k (p b)) (p c)) (p d)) (p e)) (p f)
  have r : pack (p a) (p b) (p c) (p d) (p e) (p f) = p := by
    funext i; cases i <;> rfl
  rw [r] at h
  exact h


#print axioms hookReady
end Threats.Rules

