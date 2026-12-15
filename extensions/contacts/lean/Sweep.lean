module
public import Targets
public import Guard
@[expose] public section
/-! The relation actually checked at the end of every row search is
inclusion of target masks. The cheap component test only finds a hint. -/
namespace Contacts

def Profile (a : Row) := a.length = 8 ∧ ∀ x ∈ a, x ≤ 4

def sweep (p : Row → Bool) : Nat → Row → Bool
  | 0, a => p a
  | n+1, a => (List.range 5).all fun i => sweep p n (i::a)

theorem sweep_ok {p n a} (h : sweep p n a = true)
    (l : Row) (len : l.length = n) (v : ∀ x ∈ l, x ≤ 4) : p (l.reverse ++ a) = true := by
  induction l generalizing n a with
  | nil => subst n; exact h
  | cons x l ih =>
    subst n
    rw [List.length_cons,sweep] at h
    have hx := v x List.mem_cons_self
    rw [List.reverse_cons,List.append_assoc]
    exact ih (List.all_eq_true.mp h x (List.mem_range.mpr (by omega))) rfl
        (fun t ht => v t (List.mem_cons_of_mem _ ht))

def part (seen : Bool) (a : Row) :=
  if seen then turn (bands a) 4 1 else bands a

def plausible (q : Bool) : Row → Row → Bool
  | x::xs,y::ys => (q || decide (x ≤ y)) && plausible false xs ys
  | _,_ => true

def candidate (seen : Bool) (a : Row) (p : Row) :=
  match p,a with
  | x::xs,y::ys => decide (x ≤ y) && plausible seen xs ys
  | _,_ => false

def test (seen : Bool) (k : Nat) (rows : List Row) (a : Row) : Bool :=
  if score a < k then true else
  match rows.find? (candidate seen a) with
  | none => false
  | some p => fits (part seen a) (part seen p)

def screen (seen : Bool) (k : Nat) (rows : List Row) := sweep (test seen k rows) 8 []

theorem screen_sound {seen k rows a} (ok : screen seen k rows = true)
    (pa : Profile a) (hk : k ≤ score a) :
    ∃ p ∈ rows, Refines (part seen a) (part seen p) := by
  have h := sweep_ok ok a.reverse (by simpa using pa.1) (by simpa using pa.2)
  rw [List.reverse_reverse,List.append_nil,test,ite_eq_right (Nat.not_lt_of_ge hk)] at h
  split at h
  next => contradiction
  next x e => exact ⟨x,List.mem_of_find?_eq_some e,fits_iff.mp h⟩

theorem join_refines {g h k l} (p : Refines g h) (q : Refines k l) :
    Refines (g ++ k) (h ++ l) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨y,hy,s⟩ := p _ hx
    exact ⟨y,List.mem_append_left _ hy,s⟩
  · obtain ⟨y,hy,s⟩ := q _ hx
    exact ⟨y,List.mem_append_right _ hy,s⟩

theorem turn_join (g h b w) :
    turn (g ++ h) b w = turn g b w ++ turn h b w := by
  simp [turn,takeB,takeW]

theorem weaker_forced {a r} (h : Refines (part true a) (part true r)) :
    Refines (forced4 a) (forced4 r) := by
  unfold forced4 named
  rw [turn_join,turn_join]
  exact join_refines (refine_refl _) h

theorem forced_one {a w} (h : Safe (turn (named a) 4 w)) : w = 1 :=
  pair_forces (by decide : 4 ≠ 1)
    (List.mem_append_left (bands a) (by decide +kernel : bit 4 ||| bit 1 ∈ core)) h

end Contacts
