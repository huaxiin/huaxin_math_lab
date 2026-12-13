import Rush
import Core4
namespace Outside

/-- Bits 4y+x run from the remote side of the empty head towards the tail.
    The hexadecimal constants below are the two four-cell diagonals and
    a vertical seven starting in the first column. -/
def tile (h : Nat) : Goals :=
  ((List.range h).map fun y => 15 <<< (4*y)) ++
  ((List.range (h-3)).flatMap fun y =>
    [0x8421 <<< (4*y),0x1248 <<< (4*y)]) ++
  ((List.range (4*(h-6))).map fun i => 0x1111111 <<< i)

def partialBoard (F : Goals) (black white : Nat) : Goals :=
  (F.filter fun e => (e &&& white) == 0).map (fun e => e &&& (e ^^^ black))

/-- From the cut, row by row: XX.O / XXOX / XXOO / XOOO.
    The low bit is at the left. X is Black, O is White, '.' is free. -/
def scene (k : Nat) : Goals :=
  partialBoard (tile (k+4)) (5043 <<< (4*k)) (60488 <<< (4*k))

set_option maxHeartbeats 5000000

theorem short : Safe (scene 4) :=
  Core4.good180.weaken (covers (by decide +kernel))

-- After Black 17, every White response other than 22 leaves a forcing line.
def pressure : List Line := [
  ([(12,22),(14,11)],15,13,18),
  ([(18,15)],19,16,22),
  ([],22,12,19)]

theorem key : test (scene 5) 17 23 [22] pressure = true := by decide +kernel

-- The same key move is mandatory on the shorter board, translated by -4.
theorem shortForced : test (scene 4) 13 19 [18]
    [([(8,18),(10,7)],11,9,14), ([(14,11)],15,12,18), ([],18,8,15)] = true := by
  decide +kernel

def second := turn (scene 5) 17 22

theorem two : test second 16 23 [15,18,19] [([],18,15,19)] = true := by decide +kernel

def reply15 : List Line := [
  ([(5,13),(12,8),(6,3),(4,7)],19,14,18),
  ([(8,12),(10,11)],13,5,7),
  ([(14,11)],19,4,18)]

def reply18 : List Line := [
  ([(5,9),(10,7),(12,8)],15,0,14),
  ([(5,9),(10,7),(14,11)],15,0,12),
  ([(8,12),(9,5)],10,7,11),
  ([(9,5),(10,7)],11,8,14),
  ([(12,8)],14,11,15)]

theorem case15 : test (turn second 16 15) 9 23 [] reply15 = true := by decide +kernel
theorem case18 : test (turn second 16 18) 13 23 [] reply18 = true := by decide +kernel
theorem case19 : rush (turn second 16 19) [([(12,8),(14,11)],15,13,18)] = true := by
  decide +kernel

theorem longer : ¬Safe (scene 5) := by
  intro d
  obtain ⟨a,g,m⟩ := insist key d
  have e : a = 22 := by simpa using g
  subst a
  obtain ⟨b,r,t⟩ := insist two m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl | rfl | rfl
  · obtain ⟨w,h,_⟩ := insist case15 t
    contradiction
  · obtain ⟨w,h,_⟩ := insist case18 t
    contradiction
  · exact rushBad case19 t

theorem switches : Safe (scene 4) ∧ ¬Safe (scene 5) := ⟨short,longer⟩
#print axioms switches

end Outside

