import Ends72
open Relay Relay.Mark
namespace Threats.Density.Strict
open Arrow Correlation Octet Density Test
variable {P : Paint} {o x : Square} {d : Dir} {r : Bool}

structure Box where
  a : Int
  b : Int
  m : Nat
  n : Nat

def view (B : Box) (f : Map) := area B.a B.b B.m B.n f
def edge (B : Box) := (B.m:Int)+B.n
def size (B : Box) := (B.m:Int)*B.n

variable (B : Box)
theorem vadd (f g : Map) :
    view B (fun x => f x+g x)=view B f+view B g := boxAdd _ _ _ _ _ _
theorem vsub (f g : Map) :
    view B (fun x => f x-g x)=view B f-view B g := by
  simp only [view,area,sumSub]
theorem vscale (k : Int) (f : Map) :
    view B (fun x => k*f x)=k*view B f := boxScale _ _ _ _ _ _
theorem vconst (k : Int) : view B (fun _ => k)=k*size B := boxConst _ _ _ _ _
theorem vmono {f g : Map} (k : ∀ x, f x≤g x) : view B f≤view B g := boxMono _ _ _ _ k
theorem vpos {f : Map} (k : ∀ x, 0≤f x) : 0≤view B f := by
  have := vmono B (f:=fun _ => 0) k
  rwa [vconst,Int.zero_mul] at this

theorem additive (a : Int) (f : Int → Map) (n : Nat) :
    view B (fun x => series a (fun j => f j x) n)=series a (fun j => view B (f j)) n := by
  induction n with
  | zero => simp [series,vconst]
  | succ m ih => simp only [series,vadd,ih]

def moved (f : Map) (i j : Int) : Map := fun x => f (x.1+i,x.2+j)

theorem moves (f : Map) (k : Int) (g : ∀ x, 0≤f x ∧ f x≤k)
    (i j t : Int) (x : -t≤i) (y : i≤t) (a : -t≤j) (b : j≤t) :
    view B (moved f i j)≤view B f+(k*t)*edge B ∧
    view B f≤view B (moved f i j)+(k*t)*edge B := by
  let h := fun p => series B.b (fun q => f (p,q)) B.n
  let u := fun p => series B.b (fun q => f (p+i,q+j)) B.n
  have bound (p) : 0≤h p ∧ h p≤k*B.n :=
    ⟨nonneg (fun _ => (g _).1),capSum (b:=k) (fun _ => (g _).2)⟩
  have c := byShift _ _ bound B.a B.m i t x y
  have eq : k*B.n*t=k*t*B.n := by
    rw [Int.mul_assoc,Int.mul_comm (B.n:Int),Int.mul_assoc]
  rw [eq] at c
  have L (p) : u p≤h (p+i)+k*t ∧ h (p+i)≤u p+k*t :=
    byShift k _ (fun _ => g _) B.b B.n j t a b
  have p := sumMono B.a B.m (f:=u) (g:=fun p => h (p+i)+k*t) (fun i => (L i).1)
  have q := sumMono B.a B.m (f:=fun p => h (p+i)) (g:=fun p => u p+k*t) (fun i => (L i).2)
  rw [sumAdd,sumConst] at p q
  change series B.a u B.m ≤ series B.a h B.m+(k*t)*edge B ∧
    series B.a h B.m ≤ series B.a u B.m+(k*t)*edge B
  unfold edge
  rw [Int.mul_add (k*t)]
  omega

def movedBy (h : Square → Square) (t : Int) :=
  ∃ i j, -t≤i ∧ i≤t ∧ -t≤j ∧ j≤t ∧ ∀ x, h x=(x.1+i,x.2+j)

theorem shift (f : Map) (k : Int) (g : ∀ x, 0≤f x ∧ f x≤k)
    (h : Square → Square) (t : Int) (p : movedBy h t) :
    view B (fun x => f (h x))≤view B f+(k*t)*edge B ∧
    view B f≤view B (fun x => f (h x))+(k*t)*edge B := by
  obtain ⟨i,j,l,m,n,v,r⟩ := p
  simp only [r]
  exact moves B f k g _ _ _ l m n v

theorem oneMove (d : Dir) {a t : Int} (l : -t≤a) (u : a≤t) :
    movedBy (fun x => walk x d a) t := by
  cases d with
  | hori => exact ⟨a,0,l,u,by omega,by omega,fun _ => by simp [walk]⟩
  | vert => exact ⟨0,a,by omega,by omega,l,u,fun _ => by simp [walk]⟩
  | up => exact ⟨a,a,l,u,l,u,fun _ => rfl⟩
  | down => exact ⟨a,-a,l,u,by omega,by omega,fun _ => by simp [walk,Int.sub_eq_add_neg]⟩

theorem compose {h g : Square → Square} {a b t : Int}
    (f : movedBy h a) (k : movedBy g b) (p : a+b≤t) :
    movedBy (fun x => h (g x)) t := by
  obtain ⟨i,j,l,m,n,v,r⟩ := f
  obtain ⟨u,w,d,e,y,z,q⟩ := k
  refine ⟨u+i,w+j,by omega,by omega,by omega,by omega,?_⟩
  intro x
  simp [r,q,Int.add_assoc]

#print axioms shift
#print axioms compose
end Threats.Density.Strict

