import LayoutEight
open Relay Relay.Mark
namespace Threats.Octet
open Rules Correlation Band

/-- Independent translates by the full two-dimensional period lattice. -/
def slide (k : Square) (p : Square) : Square := (p.1+6*k.1,p.2+6*k.2)
def key (p : Square) : Square := (p.1%6,p.2%6)
def relocated (cs : List (Piece Square)) (k : Square) := (book cs).map (liftR (slide k))
def banned (cs : List (Piece Square)) (t : Pattern Square) :=
  ∃ k, pool (relocated cs k) t

variable {cs : List (Piece Square)}

theorem inj (k p q : Square) (e : slide k p=slide k q) : p=q := by
  simp only [slide,Prod.mk.injEq] at e
  apply Prod.ext <;> omega

structure Plane (cs : List (Piece Square)) : Prop where
  distinct : ((parts cs).map key).Nodup
  success : ∀ c ∈ cs, fit c ∧ Ready c.rules

theorem boardReady (t : Plane cs) : Ready (book cs) := by
  constructor
  · apply (validSpec _ _).mpr
    rintro _ ⟨r,m,rfl⟩
    obtain ⟨c,w,d⟩ := List.mem_flatMap.mp m
    exact (validSpec _ _).mp (t.success _ w).2.empty _ ⟨_,d,rfl⟩
  intro p h x e
  obtain ⟨q,v,y⟩ := sufficesClose (Rules.sum (clean t.distinct) t.success)
    p ((validSpec _ _).mp h) x e
  exact ⟨q,(validSpec _ _).mpr v,y⟩

theorem containing (t : Plane cs) (k : Square) (r : Pattern Square)
    (h : pool (relocated cs k) r) (x : Square) (w : x ∈ r.scope) :
    ∃ p ∈ parts cs, slide k p=x := by
  obtain ⟨y,m,rfl⟩ := h
  obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,v,wz⟩ := List.mem_flatMap.mp u
  rw [show (pattern (liftR (slide k) z)).scope = _ from shiftSupport _ _] at w
  obtain ⟨p,b,a⟩ := List.mem_map.mp w
  exact ⟨p,List.mem_flatMap.mpr ⟨_,v,(t.success _ v).1 _ wz _ b⟩,a⟩

theorem planeClosed (t : Plane cs) : ClosedUnder (banned cs) := by
  intro x ts n h
  obtain ⟨r,m⟩ := someMember n
  obtain ⟨⟨k,u⟩,v,_⟩ := h r m
  obtain ⟨p,a,e⟩ := containing t k r u x v
  have all : common (pool (relocated cs k)) x ts := by
    intro y b
    obtain ⟨⟨j,w⟩,ry⟩ := h y b
    obtain ⟨q,d,f⟩ := containing t j y w x ry.1
    have eq := e.trans f.symm
    simp only [slide,Prod.mk.injEq] at eq
    have same : key p = key q := by
      apply Prod.ext <;> simp only [key] <;> omega
    have id := residuesUnique t.distinct _ _ a d same
    subst q
    have uniq : k=j := by apply Prod.ext <;> omega
    exact ⟨uniq.symm ▸ w,ry⟩
  obtain ⟨q,y,z⟩ := harmony (transfer (boardReady t) (slide k) (inj k)) x ts n all
  exact ⟨q,⟨k,y⟩,z⟩

theorem emptyBoard (t : Plane cs) : Avoid (banned cs) (fun _ => free) := by
  rintro u ⟨k,m⟩
  exact (validSpec _ _).mp (transfer (boardReady t) (slide k) (inj k)).empty u m

theorem additive (d : Dir) (x : Square) (k : Square) :
    coord d (slide k x) = coord d x + coord d (6*k.1,6*k.2) := by
  cases d <;> simp only [coord,slide] <;> omega

theorem visiblePlane (h : ∀ r ∈ book cs, two r) :
    separates (Avoid (banned cs)) twoAxes := by
  apply separatesAvoid
  rintro t ⟨k,r,m,rfl⟩
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,⟨d,e,v,w,rfl⟩,t⟩ := h a u
  let i := v + coord d (6*k.1,6*k.2)
  let j := w + coord e (6*k.1,6*k.2)
  refine ⟨_,⟨d,e,i,j,rfl⟩,?_⟩
  intro p g
  change p ∈ support _ at g
  rw [shiftSupport] at g
  obtain ⟨x,f,rfl⟩ := List.mem_map.mp g
  rw [additive,additive]
  exact (t x f).imp (fun a => congrArg (· + coord d (6*k.1,6*k.2)) a)
    (fun a => congrArg (· + coord e (6*k.1,6*k.2)) a)

theorem guardedPlane {k : Square} {g : List Square} (a : complete (relocated cs k) g)
    (j : Square) (p : Board Square) (s : Avoid (banned cs) p)
    (u : ∀ i ∈ g.map (slide j), p i=black) : False := by
  obtain ⟨r,m,v⟩ := a
  obtain ⟨y,w,rfl⟩ := List.mem_map.mp m
  let z := liftR (slide (k.1+j.1,k.2+j.2)) y
  apply s _ ⟨(k.1+j.1,k.2+j.2),z,List.mem_map.mpr ⟨y,w,rfl⟩,rfl⟩
  intro i hi
  change i ∈ support (liftR _ _) at hi
  rw [shiftSupport] at hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have sub : slide k x ∈ support (liftR (slide k) y) := by
    rw [shiftSupport]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have b := u _ (List.mem_map.mpr ⟨_,v _ sub,
    show slide j (slide k x) = slide (k.1+j.1,k.2+j.2) x by apply Prod.ext <;> simp only [slide,Int.mul_add] <;> omega⟩)
  exact ⟨by simp [b],fun _ => b⟩

#print axioms planeClosed
#print axioms visiblePlane
#print axioms guardedPlane
end Threats.Octet


