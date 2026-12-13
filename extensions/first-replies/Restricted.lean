import Parallel
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {d : Dir} {o : Square} {R : Square → Prop}

@[simp] theorem stay (x : Square) (d : Dir) : walk x d 0=x := by
  cases d <;> simp [walk]

@[simp] theorem addWalk (x : Square) (d : Dir) (i j : Int) :
    walk (walk x d i) d j=walk x d (i+j) := by
  cases d <;> apply Prod.ext <;> simp [walk] <;> omega

def lane (x : Square) (d : Dir) : Ray := ⟨x,d,false⟩

/-- A finite piece of a real line can be played down until all
    sites outside R are black and the rest of the piece is free. -/
def loadable (I : Board Square → Prop) (R : Square → Prop) (d : Dir) :=
  ∀ x, ∃ q, I q ∧ ∀ i : Int, -6≤i → i≤6 →
    (R (walk x d i) → q (walk x d i)=free) ∧
    (¬R (walk x d i) → q (walk x d i)=black)

theorem loaded (c : Closed (loss lines) I) (h : committed I M p false) (d : Dir) :
    loadable I (retain p M d) d := by
  intro x
  let f (i : Nat) := walk x d ((i:Int)-6)
  let l := (List.range 13).map f
  have n : l.Nodup := by
    apply quotaMap f _ List.nodup_range
    intro i _ j _ e
    have := different (lane x d) ((i:Int)-6) ((j:Int)-6) e
    omega
  have m (y) (w : y ∈ l) : coord d y=coord d x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp w
    exact same (lane x d) ((i:Int)-6)
  obtain ⟨q,v,u⟩ := remove c h n m
  refine ⟨q,v,?_⟩
  intro i a b
  apply u
  refine List.mem_map.mpr ⟨(i+6).toNat,List.mem_range.mpr (by omega),?_⟩
  exact congrArg (walk x d) (show (↑(i+6).toNat:Int)-6=i from by omega)

theorem freshSix (c : Closed (loss lines) I) (v : loadable I R d) (x : Square) :
    ∃ i j : Int, 0≤i ∧ i≤5 ∧ 0≤j ∧ j≤5 ∧ i≠j ∧ R (walk x d i) ∧ R (walk x d j) := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨q,u,e⟩ := v x
  have r : ∃ a : Int, 0≤a ∧ a≤5 ∧ R (walk x d a) := by
    apply Classical.byContradiction
    intro none
    have all (i : Int) (l : 0≤i) (b : i≤5) : q (walk x d i)=black :=
      (e i (by omega) (by omega)).2 (fun f => none ⟨i,l,b,f⟩)
    have k : q (walk x d 6)=white := must c u (lane x d) 0 6
      (fun i l r n => all i l (by omega))
    by_cases z : R (walk x d 6)
    · cases k.symm.trans ((e _ (by decide) (by decide)).1 z)
    cases k.symm.trans ((e _ (by decide) (by decide)).2 z)
  obtain ⟨a,l,r,b⟩ := r
  have full (i : Int) (y : 0≤i) (z : i≤5) (n : i≠a) : q (walk x d i)=black :=
    (e i (by omega) (by omega)).2 (fun f => miss ⟨i,a,y,z,l,r,n,f,b⟩)
  obtain ⟨w,k,t⟩ := c.play _ u _ ((e a (by omega) (by omega)).1 b)
  have six (i : Int) (y : 0≤i) (z : i≤5) : w (walk x d i)=black := by
    by_cases g : i=a
    · subst i; exact t.attack
    exact keeps t _ (full i y z g)
  have j : w (walk x d (-1))=white := must c k (lane x d) (-1) (-1)
    (fun i a b c => six i (by omega) (by omega))
  have z : w (walk x d 6)=white := must c k (lane x d) 0 6
    (fun i a b c => six i (by omega) (by omega))
  have new (i : Int) (L : -6≤i) (H : i≤6) (f : w (walk x d i)=white) : New q w (walk x d i) := by
    by_cases r : R (walk x d i)
    · exact ⟨(e i L H).1 r,f⟩
    cases f.symm.trans (keeps t _ ((e i L H).2 r))
  have eq := t.unique _ _ (new _ (by decide) (by decide) j) (new _ (by decide) (by decide) z)
  have := different (lane x d) (-1) 6 eq
  omega

theorem forcedSplit (c : Closed (loss lines) I) (v : loadable I R d) (w : R o)
    (u z a b : Int) (r : a≠b)
    (l : -6≤u) (e : u≤0) (f : -6≤z) (g : z≤0)
    (p : ∀ i, u≤i → i≤u+6 → R (walk o d i) → i=0 ∨ i=a)
    (m : ∀ i, z≤i → i≤z+6 → R (walk o d i) → i=0 ∨ i=b)
    (j : -6≤a) (k : a≤6) (s : -6≤b) (y : b≤6) (h : R (walk o d a)) (n : R (walk o d b)) :
    False := by
  obtain ⟨q,i,t⟩ := v o
  obtain ⟨r,x,L⟩ := c.play _ i _ ((t 0 (by decide) (by decide)).1 (by simpa using w))
  have force (u a : Int) (l : -6≤u) (e : u≤0)
      (p : ∀ i, u≤i → i≤u+6 → R (walk o d i) → i=0 ∨ i=a) :
      r (walk o d a)=white := by
    apply must c x (lane o d) u a
    intro i h k n
    by_cases v : i=0
    · subst i; exact L.attack
    exact keeps L _ ((t i (by omega) (by omega)).2 (fun m => (p _ h k m).elim v n))
  have eq := L.unique _ _ ⟨(t a j k).1 h,force u a l e p⟩ ⟨(t b s y).1 n,force z b f g m⟩
  exact (show a≠b by assumption) (different (lane o d) a b eq)

#print axioms loaded
#print axioms freshSix
#print axioms forcedSplit
end Threats.Density

