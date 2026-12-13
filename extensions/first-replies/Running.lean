import Race
import Six
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x y z : Square} {g : List Square}

def small (q : Board Square) (n : Nat) :=
  ∃ l : List Square, l.length≤n ∧ ∀ i, q i=black → i∈l

theorem was (u : Turn q x r) {i} (k : r i=black) (d : i≠x) : q i=black := by
  rcases u.rest i d with h|h
  · exact h.symm.trans k
  cases h.2.symm.trans k

theorem add (v : small q n) (u : Turn q x r) : small r (n+1) := by
  obtain ⟨l,m,j⟩ := v
  refine ⟨x::l,by simp [m],?_⟩
  intro i k
  by_cases d : i=x
  · simp [d]
  exact List.mem_cons_of_mem _ (j i (was u k d))

theorem whiteKept (u : Turn q x r) (k : q y=white) : r y=white := by
  by_cases h : y=x
  · subst y; cases u.legal.symm.trans k
  rcases u.rest y h with r|r
  · exact r.trans k
  exact r.2

def candidate (S : Square → Prop) (q : Board Square) (g : List Square) :=
  targets S g ∧ (∀ i, q i=black → i ∈ g) ∧ (∀ i ∈ g, q i≠white)

def spent (S : Square → Prop) (q : Board Square) :=
  ∀ g, ¬candidate S q g

def lone (S : Square → Prop) (q : Board Square) :=
  ∀ g, candidate S q g → ∀ h, candidate S q h → ∀ i ∈ g, i∈h

theorem back (u : Turn q x r) (h : candidate S r g) : candidate S q g :=
  ⟨h.1,fun i w => h.2.1 i (keeps u _ w),fun i m w => h.2.2 i m (whiteKept u w)⟩

theorem noLoss (S : Square → Prop) (w : small q n) (k : n<7) :
    ¬loss (targets S) q := by
  rintro ⟨g,h,z⟩
  obtain ⟨l,m,j⟩ := w
  obtain ⟨e,a⟩ := lengthSeven h.1
  have v : g ⊆ l := fun {i} b => j i (z i b)
  have := a.length_le_of_subset v
  omega

theorem finalLoss (w : small q 7) (d : spent S q) : ¬loss (targets S) q := by
  rintro ⟨g,h,z⟩
  obtain ⟨l,m,j⟩ := w
  apply d g
  refine ⟨h,?_,fun i v eq => by cases (z i v).symm.trans eq⟩
  intro i b
  apply Classical.byContradiction
  intro r
  obtain ⟨e,a⟩ := lengthSeven h.1
  have u : i::g ⊆ l := by
    intro y k
    rcases List.mem_cons.mp k with rfl|k
    · exact j _ b
    exact j _ (z y k)
  have := (List.nodup_cons.mpr ⟨r,a⟩).length_le_of_subset u
  simp [e] at this
  omega

theorem pass (S : Square → Prop) (f : q x=free) :
    Turn q x (Rules.afterReply q x none) ∧ here S q (Rules.afterReply q x none) := by
  refine ⟨Rules.turnTest q x f none rfl,?_⟩
  intro i h
  have := h.2
  by_cases e : i=x <;> simp [Rules.afterReply,e,h.1] at this

theorem put (S : Square → Prop) (f : q x=free) (w : S y) (a : y≠x) (b : q y=free) :
    ∃ r, Turn q x r ∧ here S q r ∧ New q r y := by
  have u := Rules.turnTest q x f (some y) (by simp [Rules.allowed,b,Ne.symm a])
  have n : New q (Rules.afterReply q x (some y)) y := ⟨b,by simp [Rules.afterReply,a]⟩
  exact ⟨_,u,fun i v => (u.unique y i n v) ▸ w,n⟩

theorem block (S : Square → Prop) (f : q x=free) (a : y≠x) (b : q y≠black) :
    ∃ r, Turn q x r ∧ here S q r ∧ (S y → r y=white) := by
  by_cases w : S y ∧ q y=free
  · obtain ⟨r,t,k,v⟩ := put S f w.1 a w.2
    exact ⟨r,t,k,fun _ => v.2⟩
  have u := pass S f
  refine ⟨_,u.1,u.2,fun e => whiteKept u.1 ?_⟩
  cases k : q y with
  | free => exact (w ⟨e,k⟩).elim
  | black => exact (b k).elim
  | white => rfl

theorem last (w : small q 6) (d : spent S q) : ¬Race S p pure 1 0 q := by
  intro R
  cases R with
  | won v => exact noLoss _ w (by decide) v
  | go x _ f j =>
    obtain ⟨u,h⟩ := pass S f
    have a := j _ u h (fun k => by omega)
    cases a with
    | won v => exact finalLoss (add w u) (fun g m => d g (back u m)) v

theorem hole (w : small q 5) (v : candidate S q g) (x : Square) :
    ∃ y ∈ g, y≠x ∧ q y=free := by
  apply Classical.byContradiction
  intro r
  obtain ⟨l,m,j⟩ := w
  obtain ⟨e,a⟩ := lengthSeven v.1.1
  have u : g ⊆ x::l := by
    intro i k
    by_cases z : i=x
    · simp [z]
    cases d : q i with
    | black => exact List.mem_cons_of_mem _ (j i d)
    | free => exact (r ⟨i,k,z,d⟩).elim
    | white => exact (v.2.2 i k d).elim
  have := a.length_le_of_subset u
  simp only [List.length_cons] at this
  omega

theorem finish (w : small q 5) (k : lone S q) : ¬Race S p pure 2 0 q := by
  intro R
  cases R with
  | won v => exact noLoss _ w (by decide) v
  | go x _ f j =>
    by_cases d : ∃ g, candidate S q g
    · obtain ⟨g,v⟩ := d
      obtain ⟨y,m,a,b⟩ := hole w v x
      obtain ⟨r,u,h,z⟩ := put S f (v.1.2 y m) a b
      exact last (add w u)
        (fun i c => c.2.2 y (k g v i (back u c) y m) z.2) (j r u h (fun l => by omega))
    obtain ⟨u,h⟩ := pass S f
    exact last (add w u) (fun g c => d ⟨g,back u c⟩) (j _ u h (fun l => by omega))

#print axioms finish
end Threats.Speed

