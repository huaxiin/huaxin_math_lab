import Crossing
import Gadget
open Relay Relay.Mark
namespace Threats.Band
open Rules Correlation

def move (N : Int) (k : Int) (p : Square) : Square := (p.1+N*k,p.2)
def residue (N : Int) (p : Square) : Square := (p.1%N,p.2)
def shifted (N : Int) (cs : List (Piece Square)) (k : Int) := (book cs).map (liftR (move N k))
def forbidden (N : Int) (cs : List (Piece Square)) (t : Pattern Square) :=
  ∃ k, pool (shifted N cs k) t

def twoAxes (R : Square → Prop) := ∃ d e : Dir, ∃ u v : Int,
  R = fun p => coord d p=u ∨ coord e p=v

def two (r : Rule Square) :=
  ∃ R, twoAxes R ∧ sits (support r) R

def complete (rs : List (Rule Square)) (g : List Square) :=
  ∃ r ∈ rs, ∀ i ∈ support r, i ∈ g

variable {N : Int} {cs : List (Piece Square)}

theorem mvInject (k : Int) (p q : Square) (e : move N k p=move N k q) : p=q := by
  simp only [move,Prod.mk.injEq] at e
  apply Prod.ext <;> omega

theorem shiftSupport {X Y : Type} (f : X → Y) (r : Rule X) :
    support (liftR f r) = (support r).map f := by
  simp [support,liftR]

theorem residuesUnique {X Y : Type} {l : List X} {f : X → Y}
    (n : (l.map f).Nodup) (p q) (u : p ∈ l) (v : q ∈ l) (e : f p=f q) : p=q := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨none,t⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp u with a|a <;> rcases List.mem_cons.mp v with b|b
    · exact a.trans b.symm
    · subst p; exact False.elim (none (List.mem_map.mpr ⟨_,b,e.symm⟩))
    · subst q; exact False.elim (none (List.mem_map.mpr ⟨_,a,e⟩))
    exact ih t a b

theorem clean {X Y : Type} {l : List X} {f : X → Y}
    (n : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    obtain ⟨none,t⟩ := List.nodup_cons.mp n
    exact List.nodup_cons.mpr ⟨fun r => none (List.mem_map.mpr ⟨_,r,rfl⟩),ih t⟩

structure Layout (N : Int) (cs : List (Piece Square)) : Prop where
  nonzero : N ≠ 0
  distinct : ((parts cs).map (residue N)).Nodup
  success : ∀ c ∈ cs, fit c ∧ Ready c.rules

theorem base (t : Layout N cs) : Ready (book cs) := by
  constructor
  · apply (validSpec _ _).mpr
    rintro _ ⟨r,m,rfl⟩
    obtain ⟨c,w,d⟩ := List.mem_flatMap.mp m
    exact (validSpec _ _).mp (t.success _ w).2.empty _ ⟨_,d,rfl⟩
  intro p h x e
  obtain ⟨q,v,y⟩ := sufficesClose (Rules.sum (clean t.distinct) t.success)
    p ((validSpec _ _).mp h) x e
  exact ⟨q,(validSpec _ _).mpr v,y⟩

theorem selected (t : Layout N cs) (k : Int) (r : Pattern Square)
    (h : pool (shifted N cs k) r) (x : Square) (w : x ∈ r.scope) :
    ∃ p ∈ parts cs, move N k p=x := by
  obtain ⟨y,m,rfl⟩ := h
  obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,v,wz⟩ := List.mem_flatMap.mp u
  rw [show (pattern (liftR (move N k) z)).scope = _ from shiftSupport _ _] at w
  obtain ⟨p,b,a⟩ := List.mem_map.mp w
  exact ⟨p,List.mem_flatMap.mpr ⟨_,v,(t.success _ v).1 _ wz _ b⟩,a⟩

theorem periodicClosed (t : Layout N cs) : ClosedUnder (forbidden N cs) := by
  intro x ts n h
  obtain ⟨r,m⟩ := someMember n
  obtain ⟨⟨k,u⟩,v,_⟩ := h r m
  obtain ⟨p,a,e⟩ := selected t k r u x v
  have all : common (pool (shifted N cs k)) x ts := by
    intro y b
    obtain ⟨⟨j,w⟩,ry⟩ := h y b
    obtain ⟨q,d,f⟩ := selected t j y w x ry.1
    have eq := e.trans f.symm
    simp only [move,Prod.mk.injEq] at eq
    have same : residue N p = residue N q := by
      have hh := congrArg (fun i => i%N) eq.1
      simp only [Int.add_mul_emod_self_left] at hh
      exact Prod.ext hh eq.2
    have id := residuesUnique t.distinct _ _ a d same
    subst q
    have uniq : k=j := Int.eq_of_mul_eq_mul_left t.nonzero (Int.add_left_cancel eq.1)
    exact ⟨uniq.symm ▸ w,ry⟩
  obtain ⟨q,y,z⟩ := harmony (transfer (base t) (move N k) (mvInject k)) x ts n all
  exact ⟨q,⟨k,y⟩,z⟩

theorem start (t : Layout N cs) : Avoid (forbidden N cs) (fun _ => free) := by
  rintro u ⟨k,m⟩
  exact (validSpec _ _).mp (transfer (base t) (move N k) (mvInject k)).empty u m

theorem translate (d : Dir) (x : Square) (k : Int) :
    coord d (move N k x) = coord d x + coord d (N*k,0) := by
  cases d <;> simp only [coord,move] <;> omega

theorem observable (h : ∀ r ∈ book cs, two r) :
    separates (Avoid (forbidden N cs)) twoAxes := by
  apply separatesAvoid
  rintro t ⟨k,r,m,rfl⟩
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,⟨d,e,v,w,rfl⟩,t⟩ := h a u
  let i := v + coord d (N*k,0)
  let j := w + coord e (N*k,0)
  refine ⟨_,⟨d,e,i,j,rfl⟩,?_⟩
  intro p g
  change p ∈ support _ at g
  rw [shiftSupport] at g
  obtain ⟨x,f,rfl⟩ := List.mem_map.mp g
  rw [translate,translate]
  exact (t x f).imp (fun a => congrArg (· + coord d (N*k,0)) a)
    (fun a => congrArg (· + coord e (N*k,0)) a)

theorem guarded {k : Int} {g : List Square} (a : complete (shifted N cs k) g)
    (j : Int) (p : Board Square) (s : Avoid (forbidden N cs) p)
    (u : ∀ i ∈ g.map (move N j), p i=black) : False := by
  obtain ⟨r,m,v⟩ := a
  obtain ⟨y,w,rfl⟩ := List.mem_map.mp m
  let z := liftR (move N (k+j)) y
  apply s _ ⟨k+j,z,List.mem_map.mpr ⟨y,w,rfl⟩,rfl⟩
  intro i hi
  change i ∈ support (liftR _ _) at hi
  rw [shiftSupport] at hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have sub : move N k x ∈ support (liftR (move N k) y) := by
    rw [shiftSupport]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have b := u _ (List.mem_map.mpr ⟨_,v _ sub,
    show move N j (move N k x) = move N (k+j) x by apply Prod.ext <;> simp only [move,Int.mul_add] <;> omega⟩)
  exact ⟨by simp [b],fun _ => b⟩

#print axioms periodicClosed
#print axioms observable
#print axioms guarded
end Threats.Band

