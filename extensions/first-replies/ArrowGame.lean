import ArrowOrder
import Critical
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation

/-- true means no earlier stone on this whole line, false means no
    earlier white. The test is made immediately before the attack. -/
def quiet (p : Table) (pure : Bool) (x : Square) (q : Board Square) :=
  ∀ i, onRay p x i → q i ≠ white ∧ (pure=true → q i=free)

def departure (p : Table) (pure : Bool) (G : List Square) (q : Board Square)
    (x : Square) (r : Board Square) :=
  x ∈ G ∧ quiet p pure x q ∧ ¬ New q r (p.tip x)

def untouched (G : List Square) (d : Dir) (z : Square) (q : Board Square) :=
  ∀ i, i ∉ G → coord d i=coord d z → q i=free

def oneLeft (G : List Square) (d : Dir) (q : Board Square) :=
  ∃ z ∈ G, q z=free ∧ (∀ i ∈ G, i≠z → q i=black) ∧ untouched G d z q

/-- By n more attacks, force either a departure at an attack in G
    or one gap in G with its exterior still empty on the line.
    Only points of G or their proposed neighbours are used by Black. -/
inductive Press (p : Table) (pure : Bool) (G : List Square) (d : Dir) :
    Nat → Board Square → Prop where
  | last {n q} : oneLeft G d q → Press p pure G d n q
  | strike {n q} (x : Square) (loc : x ∈ G ∨ ∃ y ∈ G, x=p.tip y)
      (u : q x=free) (a : ∀ r, Turn q x r →
       ¬ departure p pure G q x r → Press p pure G d n r) : Press p pure G d (n+1) q

variable {p : Table} {G s : List Square} {d : Dir} {pure : Bool}
variable {x y z : Square} {q r : Board Square}

theorem unchanged (t : Turn q x r) (e : New q r y) (u : z≠x) (v : z≠y) :
    r z=q z :=
  (t.rest z u).resolve_right fun w => v (t.unique z y w e)

theorem march (p : Table) (pure : Bool) (G : List Square) (d : Dir) (z : Square)
    (onLine : ∀ x ∈ G, ∀ y ∈ G, coord d x=coord d y) (m : z ∈ G)
    (v : ∀ x ∈ s, cross p d x) (sub : s ⊆ G) (n : s.Nodup) (u : z ∉ s)
    (o : ordered p s) (q : Board Square)
    (reserve : q z=free)
    (fresh : ∀ x ∈ s, quiet p true x q)
    (ext : untouched G d z q)
    (taken : ∀ i ∈ G, i≠z → i ∉ s → q i=black) :
    Press p pure G d s.length q := by
  induction s generalizing q with
  | nil =>
    exact .last ⟨z,m,reserve,(fun i a e => taken i a e (by simp)),ext⟩
  | cons x s ih =>
    have gx := sub List.mem_cons_self
    have free := (fresh x List.mem_cons_self x rfl).2 rfl
    apply Press.strike x (.inl gx) free
    intro r turn no
    have f : New q r (p.tip x) := by
      apply Classical.byContradiction
      intro ne
      have k := fresh x List.mem_cons_self
      exact no ⟨gx,fun i h => ⟨(k i h).1,fun _ => (k i h).2 rfl⟩,ne⟩
    · have nd := List.nodup_cons.mp n
      have a := List.pairwise_cons.mp o
      have add (i) (l : i ∈ s) := List.mem_cons_of_mem x l
      have diff (i) (e : i ∈ G) : i≠p.tip x := by
        intro h
        subst i
        exact outside (v x List.mem_cons_self) (onLine x gx _ e)
      have nz : z≠x := by
        intro eq
        exact u (List.mem_cons.mpr (.inl eq))
      apply ih (fun i l => v i (add i l)) (fun {i} l => sub (add i l))
        nd.2 (fun m => u (add z m)) a.2 r
      · exact (unchanged turn f nz (diff z m)).trans reserve
      · intro y h i k
        have b : i≠x := by
          intro b
          subst i
          exact offRay (fun j : x=y => nd.1 (j.symm ▸ h))
            (onLine x gx y (sub (add y h))) (v y (add y h)) k
        have c : i≠p.tip x := by
          intro c
          subst i
          exact a.1 y h k
        rw [unchanged turn f b c]
        exact fresh y (add y h) i k
      · intro i r h
        have b : i≠x := fun j => r (j.symm ▸ gx)
        have k : i≠p.tip x := by
          intro e
          subst i
          exact outside (v x List.mem_cons_self) ((onLine x gx z m).trans h.symm)
        exact (unchanged turn f b k).trans (ext i r h)
      intro i e ne l
      by_cases b : i=x
      · exact b.symm ▸ turn.attack
      exact keeps turn i (taken i e ne (by simp [b,l]))

theorem distinctAttack (v : Flight p d s) (n : s.Nodup) (sub : s ⊆ G)
    (onLine : ∀ x ∈ G, ∀ y ∈ G, coord d x=coord d y)
    (m : z ∈ G) (u : z ∉ s) (all : ∀ i ∈ G, i≠z → i ∈ s) (pure : Bool) :
    Press p pure G d s.length (fun _ => free) := by
  obtain ⟨t,b,h⟩ := schedule v n
  rw [← b.length_eq]
  exact march p pure G d z onLine m (fun i a => v.cuts i (b.subset a))
    (fun {_} a => sub (b.subset a)) (b.symm.nodup n) (fun r => u (b.subset r))
    h _ rfl (fun _ _ _ _ => ⟨by decide,fun _ => rfl⟩)
    (fun _ _ _ => rfl)
    (fun i e ne w => False.elim (w (b.symm.subset (all i e ne))))

#print axioms march
#print axioms distinctAttack
end Threats.Arrow

