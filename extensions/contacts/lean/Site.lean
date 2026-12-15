module
public import Sweep
public import Arena
meta import Sweep
@[expose] public section
/-! # The local arena

A commitment is made on first entry. A row of score >= k promises a
superset of k windows and therefore witnesses a commitment of size k.
Black may pick any one of 32 physical cells. An expired local cell acts
as a pass. The separate marker will never be a real move of this arena.
-/
namespace Contacts

def Within (g : Game) := ∀ i, Has (support g) i → i < 32

theorem within_bound {g} (p : Within g) : support g < 2^32 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bool.eq_false_iff.mpr (fun h => (Nat.not_lt_of_ge hi) (p i h))

theorem within_base {a : Row} (p : Profile a) : Within (named a ++ ins) := by
  have q : sweep (fun x => decide (support (named x ++ ins) < 2^32)) 8 [] = true := by
    native_decide
  have h := sweep_ok q a.reverse (by simpa using p.1) (by simpa using p.2)
  rw [List.reverse_reverse,List.append_nil] at h
  have b := of_decide_eq_true h
  intro i t
  apply Nat.lt_of_not_ge
  intro r
  have x := Nat.ge_two_pow_of_testBit t
  have y : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) r
  exact Nat.not_le_of_lt b (Nat.le_trans y x)

theorem takeB_join (g h b) : takeB (g++h) b = takeB g b ++ takeB h b := by
  simp [takeB]
theorem takeW_join (g h w) : takeW (g++h) w = takeW g w ++ takeW h w := by
  simp [takeW]
theorem takeB_sub {g b} : Sub (support (takeB g b)) (support g) := by
  intro i h
  obtain ⟨u,m,t⟩ := has_support.mp h
  obtain ⟨z,hz,rfl⟩ := mem_B.mp m
  exact has_support.mpr ⟨z,hz,(has_cut.mp t).1⟩
theorem takeW_sub {g w} : Sub (support (takeW g w)) (support g) := by
  intro i h
  obtain ⟨e,m,t⟩ := has_support.mp h
  exact has_support.mpr ⟨e,(mem_W.mp m).1,t⟩
theorem not_black_bit (g b) : ¬Has (support (takeB g b)) b := by
  intro h
  obtain ⟨u,m,t⟩ := has_support.mp h
  obtain ⟨z,hz,rfl⟩ := mem_B.mp m
  exact (has_cut.mp t).2 rfl

theorem takeB_strict {g b} (h : Has (support g) b) : support (takeB g b) < support g := by
  have r := Nat.le_of_testBit (takeB_sub (g:=g) (b:=b))
  apply Nat.lt_of_le_of_ne r
  intro z
  exact not_black_bit g b (z.symm ▸ h)

structure Pos where
  g : Game
  l : Game
  inside : Within (g ++ l)

namespace Pos
def initial (a : Row) (p : Profile a) : Pos := ⟨named a,ins,within_base p⟩
def black (s : Pos) (b : Nat) : Pos := by
  refine ⟨takeB s.g b,takeB s.l b,?_⟩
  rw [←takeB_join]
  exact fun i h => s.inside i (takeB_sub i h)
def white (s : Pos) (w : Nat) : Pos := by
  refine ⟨takeW s.g w,takeW s.l w,?_⟩
  rw [←takeW_join]
  exact fun i h => s.inside i (takeW_sub i h)
def weight (s : Pos) := support (s.g ++ s.l)
theorem bound (s : Pos) : s.weight < 2^32 := within_bound s.inside
theorem decreases {s : Pos} {b} (p : Has s.weight b) : (s.black b).weight < s.weight := by
  change support (takeB s.g b ++ takeB s.l b) < support (s.g ++ s.l)
  rw [←takeB_join]
  exact takeB_strict p
theorem drops (s : Pos) (w) : (s.white w).weight ≤ s.weight := by
  change support (takeW s.g w ++ takeW s.l w) ≤ support (s.g ++ s.l)
  rw [←takeW_join]
  exact Nat.le_of_testBit takeW_sub
theorem marker_out (s : Pos) : ¬Has s.weight 32 := fun h => Nat.lt_irrefl 32 (s.inside 32 h)
theorem no_g (s : Pos) : ¬Has (support s.g) 32 := by
  intro h
  obtain ⟨e,m,r⟩ := has_support.mp h
  exact s.marker_out (has_support.mpr ⟨e,List.mem_append_left _ m,r⟩)
theorem no_l (s : Pos) : ¬Has (support s.l) 32 := by
  intro h
  obtain ⟨e,m,r⟩ := has_support.mp h
  exact s.marker_out (has_support.mpr ⟨e,List.mem_append_right _ m,r⟩)
theorem pass (s : Pos) : s.white 32 = s := by
  have a := pass_w s.no_g
  have b := pass_w s.no_l
  cases s
  exact (by simp_all [white])
end Pos

inductive Site where
  | blank (k : Nat)
  | fixed (s : Pos)

namespace Site
def good : Site → Prop
  | blank _ => True
  | fixed s => 0 ∉ s.g
def cost : Site → Nat
  | blank _ => 0
  | fixed s => s.l.count 0

def B : Site → Fin 32 → Site → Prop
  | blank k, b, t => ∃ a, ∃ p : Profile a, k ≤ score a ∧ t = fixed ((Pos.initial a p).black b)
  | fixed s, b, t => t = fixed (s.black b)

def W : Site → Site → Prop
  | blank k, t => t = blank k ∨ ∃ a, ∃ p : Profile a, k ≤ score a ∧
                          ∃ w : Fin 32, t = fixed ((Pos.initial a p).white w)
  | fixed s, t => ∃ w : Nat, t = fixed (s.white w)

def game : Arena where
  S := Site
  I := Fin 32
  good := good
  cost := cost
  B := B
  W := W
  pass s := by
    cases s with
    | blank k => exact .inl rfl
    | fixed s => exact ⟨32,congrArg fixed s.pass.symm⟩

end Site
end Contacts
