import PlaneEight
open Relay Relay.Mark
namespace Threats.Octet
open Rules Correlation Band Intervals
theorem quotaMap {X : Type} (f : Nat → X) (ns : List Nat)
    (n : ns.Nodup) (h : ∀ i ∈ ns, ∀ j ∈ ns, f i = f j → i=j) :
    (ns.map f).Nodup := by
  induction ns with
  | nil => exact List.nodup_nil
  | cons i ns ih =>
    obtain ⟨e,u⟩ := List.nodup_cons.mp n
    apply List.nodup_cons.mpr
    constructor
    · intro m
      obtain ⟨j,r,v⟩ := List.mem_map.mp m
      have eq := h j (List.mem_cons_of_mem i r) i List.mem_cons_self v
      exact e (eq ▸ r)
    exact ih u (fun a x b y => h a (List.mem_cons_of_mem i x) b (List.mem_cons_of_mem i y))


def axis (p : Square) (d : Dir) (q : Square) : Prop := coord d q = coord d p

theorem asAxis (p : Square) (d : Dir) : axes (axis p d) := ⟨d,coord d p,rfl⟩

def strip8 (g : List Square) := windows g ∧ ∀ i ∈ g, 0 ≤ i.2 ∧ i.2 < 8

def width : Dir → Nat
  | .hori => 15
  | _ => 8

def need : Dir → Nat
  | .hori => 4
  | _ => 2

def beam (p : Square) (d : Dir) :=
  (List.range (width d)).map fun (i : Nat) => walk p d i

theorem simple (p : Square) (d : Dir) : (beam p d).Nodup := by
  apply quotaMap _ _ List.nodup_range
  intro i _ j _ e
  cases d <;> simp only [walk,Prod.mk.injEq] at e <;> omega

theorem member {p q : Square} {d : Dir} (u : q ∈ beam p d) :
    ∃ i : Int, 0 ≤ i ∧ i < (width d : Int) ∧ q = walk p d i := by
  obtain ⟨i,w,e⟩ := List.mem_map.mp u
  have r := List.mem_range.mp w
  exact ⟨i,by omega,by omega,e.symm⟩

theorem anchored (p : Square) (d : Dir) : sits (beam p d) (axis p d) := by
  intro q h
  obtain ⟨i,_,_,rfl⟩ := member h
  cases d <;> simp only [axis,coord,walk] <;> omega

def atHeight (p : Square) (d : Dir) := ∀ i ∈ beam p d, 0 ≤ i.2 ∧ i.2 < 8

theorem firstSpan (p : Square) (d : Dir) : run8 p d <:+: beam p d := by
  cases d
  · refine ⟨[], (List.range 7).map (fun (i : Nat) => walk p .hori (8+(i:Int))),?_⟩
    rfl
  all_goals exact ⟨[],[],by simp [run8,beam,width]⟩

theorem lastSpan (p : Square) :
    run8 (walk p .hori 7) .hori <:+: beam p .hori := by
  refine ⟨(List.range 7).map (fun (i : Nat) => walk p .hori i),[],?_⟩
  simp [run8,beam,width,walk,List.range_succ,Int.add_assoc]

theorem cellCount (q : Pairs Square) : (cells q).length = 2*q.length := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    change (cells q).length + 2 = _
    rw [List.length_cons]
    omega

variable {I : Board Square → Prop}

open Classical in
noncomputable def kept (I : Board Square → Prop) (p : Square) (d : Dir) :=
  (beam p d).filter (fun x => decide (owner I (axis p d) x))

theorem keptMem {p q : Square} {d : Dir} :
    q ∈ kept I p d ↔ q ∈ beam p d ∧ owner I (axis p d) q := by
  classical
  simp [kept]

theorem access (c : Closed (loss strip8) I) (p : Square) (d : Dir)
    (h : atHeight p d) : need d ≤ (kept I p d).length := by
  let L (g : List Square) := windows g ∧ g <:+: beam p d
  have inside (g : List Square) (t : L g) : g <:+: beam p d ∧ filled I g :=
    ⟨t.2,fun b k f => c.safe b k ⟨g,⟨t.1,fun x v => h _ (t.2.subset v)⟩,f⟩⟩
  obtain ⟨q,n,u,w⟩ := ownedPacking c _ (simple p d) (anchored p d) inside
  have sub : cells q ⊆ kept I p d := fun i e => keptMem.mpr ⟨n.inside e,u i e⟩
  have quota := n.disjoint.length_le_of_subset sub
  rw [cellCount] at quota
  obtain ⟨⟨a,b⟩,t,ma,mb⟩ := w _ ⟨⟨p,d,rfl⟩,firstSpan p d⟩
  have lo : 1 ≤ q.length := List.length_pos_of_mem t
  cases d
  case hori =>
    obtain ⟨⟨i,j⟩,r,si,sj⟩ := w _ ⟨⟨walk p .hori 7,.hori,rfl⟩,lastSpan p⟩
    have ne : (a,b) ≠ (i,j) := by
      intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have ab : a≠b := (oneMate n.disjoint (x:=a) (y:=b) (.inl t) (.inl t)).2
      have joint (v : Square) (u : v ∈ run8 p .hori)
          (l : v ∈ run8 (walk p .hori 7) .hori) : v = walk p .hori 7 := by
        obtain ⟨x,_,_,rfl⟩ := locate u
        obtain ⟨y,_,_,e⟩ := locate l
        simp only [walk,Prod.mk.injEq] at e
        have xe : x = 7 := by omega
        rw [xe]
      exact ab ((joint a ma si).trans (joint b mb sj).symm)
    have little : [(a,b),(i,j)] ⊆ q := by simp [List.cons_subset,t,r]
    have two : [(a,b),(i,j)].Nodup := by simp [ne]
    have large : 2 ≤ q.length := two.length_le_of_subset little
    simp only [need]; omega
  all_goals simp only [need]; omega

#print axioms access
end Threats.Octet

