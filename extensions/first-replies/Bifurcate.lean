import Ninth
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet Program
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}
variable {q r : Board Square} {s t : Ray} {a b : Int}

def chosen (a i : Int) := 1≤i ∧ i≤5 ∧ i≠a
def uses (s : Ray) (a : Int) (x : Square) := ∃ i, chosen a i ∧ x=pos s i
def four (p : Table) (M : Square → Prop) (s : Ray) (a : Int) :=
  1≤a ∧ a≤5 ∧ ∀ i, chosen a i → ¬slot p M s i

theorem selectFour (u : Closed (loss lines) I) (v : committed I M p true)
    (j : oneToOne p M) (w : thin p M s) : ∃ a, four p M s a := by
  by_cases h : slot p M s 1
  · refine ⟨1,by decide,by decide,?_⟩
    intro i k m
    exact k.2.2 (w i 1 k.1 k.2.1 (by decide) (by decide) m h)
  obtain ⟨a,l,r,k⟩ := spare u v (fun _ => j) s w h
  exact ⟨a,by omega,r,fun i x => k i x.1 x.2.1 x.2.2⟩

theorem status (h : four p M s a) {x : Square} (m : uses s a x) :
    M x ∧ cross p s.d x := by
  obtain ⟨i,e,rfl⟩ := m
  exact Classical.byContradiction (h.2.2 i e)

def pre (p : Table) (x y : Square) := ¬onRay p y x ∧ ¬onRay p y (p.tip x)

theorem orderedFour (h : four p M s a) (j : oneToOne p M) :
    ∃ l : List Square, (∀ x, x ∈ l ↔ uses s a x) ∧ l.Pairwise (pre p) := by
  classical
  let f (i : Nat) := pos s (i:Int)
  let b := (List.range 6).filter (fun (i : Nat) => decide (chosen a (i:Int)))
  let xs := b.map f
  have mem (x) : x ∈ xs ↔ uses s a x := by
    constructor
    · intro r
      obtain ⟨i,m,n⟩ := List.mem_map.mp r
      exact ⟨_,of_decide_eq_true (List.mem_filter.mp m).2,n.symm⟩
    rintro ⟨i,k,rfl⟩
    have z := k.1
    have y := k.2.1
    have eq : (i.toNat:Int)=i := by omega
    refine List.mem_map.mpr ⟨i.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
    · exact decide_eq_true (eq.symm ▸ k : chosen a ↑i.toNat)
    exact congrArg (pos s) eq
  have nd : xs.Nodup := by
    apply quotaMap f b (List.nodup_range.sublist List.filter_sublist)
    intro i _ k _ e
    have := different s i k e
    omega
  have use (x) (u : x ∈ xs) := status h ((mem _).mp u)
  have ax (x) (m : x ∈ xs) : coord s.d x=coord s.d s.base := by
    obtain ⟨i,_,rfl⟩ := (mem _).mp m
    exact same s i
  have v : Flight p s.d xs :=
    ⟨fun x i y u => (ax _ i).trans (ax _ u).symm,fun x i => (use _ i).2,
      fun x i y u => j _ (use x i).1 _ (use y u).1⟩
  obtain ⟨l,r,g⟩ := schedule v nd
  refine ⟨l,fun x => (r.mem_iff).trans (mem x),withDistinct (r.symm.nodup nd) g ?_⟩
  intro x i y u n e
  exact ⟨offRay n (v.line x (r.subset i) y (r.subset u)) (use _ (r.subset u)).2,e⟩

def live (s : Ray) (a : Int) (q : Board Square) :=
  q s.base=free ∧ (∀ i, chosen a i → q (pos s i)=black) ∧
  q (pos s a)=free ∧ q (pos s (-1))=free ∧ q (pos s 6)=free

theorem priority (u : Closed (loss lines) I) (h : live s a q) (l : 1≤a) (e : a≤5)
    (t : Turn q s.base r) (k : I r) : ∃ z, New q r z ∧ coord s.d z=coord s.d s.base := by
  apply Classical.byContradiction
  intro no
  have empty (i : Int) (g : q (pos s i)=free) (d : i≠0) : r (pos s i)=free := by
    have n : pos s i≠s.base := fun b => d (different s i 0 (b.trans (zero s).symm))
    exact ((t.rest _ n).resolve_right (fun j => no ⟨_,j,same s i⟩)).trans g
  apply openSix u k s a (by omega) e _
    (empty _ h.2.2.1 (by omega)) (empty _ h.2.2.2.1 (by decide)) (empty _ h.2.2.2.2 (by decide))
  intro i l b n
  by_cases z : i=0
  · subst i;rw [zero];exact t.attack
  exact keeps t _ (h.2.1 i ⟨by omega,b,n⟩)

#print axioms orderedFour
#print axioms priority
end Threats.Density

