import Windows
namespace Flex.Grid
variable {α β : Type} {w h : Nat}
theorem ndMap (f : α → β) (u : ∀ x y, f x=f y → x=y)
    {s : List α} (n : s.Nodup) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.map_cons,List.nodup_cons]
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    refine ⟨?_,ih b⟩
    intro q
    obtain ⟨z,e,m⟩ := List.mem_map.mp q
    exact a (u _ _ m ▸ e)

def product (s t : List Nat) := s.flatMap (fun x => t.map (fun y => (x,y)))
def box (w h : Nat) := product (List.range w) (List.range h)
@[simp] theorem onBox {p : Pt} : p∈box w h ↔ p.1<w ∧ p.2<h := by
  cases p;simp [box,product]

theorem productNd {s t : List Nat} (n : s.Nodup) (m : t.Nodup) : (product s t).Nodup := by
  induction s with
  | nil => simp [product]
  | cons x s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    unfold product
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨ndMap (fun y => (x,y)) (fun _ _ h => (Prod.mk.inj h).2) m,ih b,?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨z,f,g⟩ := List.mem_flatMap.mp hq
    obtain ⟨_,_,e⟩ := List.mem_map.mp g
    exact a ((Prod.mk.inj e).1 ▸ f)

theorem sizeProduct (s t : List Nat) : (product s t).length = s.length*t.length := by
  induction s with
  | nil => simp [product]
  | cons x s ih =>
    unfold product at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem boxNd (w h : Nat) : (box w h).Nodup := productNd List.nodup_range List.nodup_range
@[simp] theorem boxSize (w h : Nat) : (box w h).length = w*h := by
  simp [box,sizeProduct]

def atIndex (s : List Window) (i : Nat) : Window :=
  if m : i<s.length then s[i] else ⟨.east,0,0⟩

def make (w h : Nat) (s : List Window) (nd : s.Nodup) : Patch 6 where
  V := box w h
  E := List.range s.length
  w := atIndex s
  nv := boxNd _ _
  ne := List.nodup_range
  different := by
    intro i hi j hj g
    have u := List.mem_range.mp hi
    have v := List.mem_range.mp hj
    rw [atIndex,atIndex,dite_eq_left u,dite_eq_left v] at g
    exact nd.getElem_inj.mp g

theorem atMem {s : List Window} {i : Nat} (m : i∈List.range s.length) :
    atIndex s i ∈ s := by
  have h := List.mem_range.mp m
  rw [atIndex,dite_eq_left h]
  exact List.getElem_mem _

/-- Ordinary sevens specified by their lower-left bounding corner. -/
def win : Dir → Pt → Window
  | .east, p => ⟨.east,p.2,p.1⟩
  | .north, p => ⟨.north,p.1,p.2⟩
  | .rise, p => ⟨.rise,(p.1:Int)-p.2,p.2⟩
  | .fall, p => ⟨.fall,(p.1:Int)+6+p.2,p.2⟩

def squareAt : Dir → Pt → Nat → Pt
  | .east,p,i => (p.1+i,p.2)
  | .north,p,i => (p.1,p.2+i)
  | .rise,p,i => (p.1+i,p.2+i)
  | .fall,p,i => (p.1+(6-i),p.2+i)

theorem ordinary (d : Dir) (p q : Pt) :
    (win d p).covers 6 q ↔ ∃ i, i≤6 ∧ squareAt d p i=q := by
  constructor
  · intro a
    refine ⟨axis d q-axis d p,?_⟩
    cases d <;> cases q <;> simp [win,axis,Window.covers,tag,squareAt] at * <;> omega
  rintro ⟨i,h,rfl⟩
  cases d <;> simp [win,squareAt,Window.covers,tag,axis] <;> omega
end Flex.Grid
