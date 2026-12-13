import Group
import Mosaic
import SharpSeven
open Relay Relay.Mark
namespace Threats.Star
open Group Correlation
inductive Site | a | b | c | d | e | f | g | h deriving DecidableEq, Inhabited
open Site

def targets : List (List Site) := [[a,b,c],[a,d,g],[b,d,f],[b,e,h],[b,g],[c,e,g],[f,g,h]]
def member (r : List Site) := r ∈ targets

def order : List Site := [a,b,c,d,e,f,g,h]
def mate (x : Site) : Site → Site :=
  match x with
  | a => fun
    | a => b
    | b => a
    | c => e
    | d => g
    | e => c
    | f => h
    | g => d
    | h => f
  | b => fun
    | a => c
    | b => g
    | c => a
    | d => f
    | e => h
    | f => d
    | g => b
    | h => e
  | c => fun
    | a => d
    | b => c
    | c => b
    | d => a
    | e => g
    | f => h
    | g => e
    | h => f
  | d => fun
    | a => g
    | b => d
    | c => e
    | d => b
    | e => c
    | f => h
    | g => a
    | h => f
  | e => fun
    | a => d
    | b => e
    | c => g
    | d => a
    | e => b
    | f => h
    | g => c
    | h => f
  | f => fun
    | a => d
    | b => f
    | c => e
    | d => a
    | e => c
    | f => b
    | g => h
    | h => g
  | g => fun
    | a => d
    | b => g
    | c => e
    | d => a
    | e => c
    | f => h
    | g => b
    | h => f
  | h => fun
    | a => d
    | b => h
    | c => e
    | d => a
    | e => c
    | f => g
    | g => f
    | h => b
theorem goodBook : SwitchPair member mate := by
  refine ⟨?_,?_,?_⟩
  · intro x i; cases x <;> cases i <;> decide +kernel
  · intro x i; cases x <;> cases i <;> rfl
  intro x s m
  have v : order.all fun y => targets.all fun u =>
      decide (mate y y ∈ u) || u.any fun i => decide (mate y i ∈ u) := by decide +kernel
  have mem : x ∈ order := by cases x <;> simp [order]
  have z := List.all_eq_true.mp (List.all_eq_true.mp v x mem) s m
  simpa using z

def pos : Site → Square
  | a => (2,0)
  | b => (0,0)
  | c => (1,0)
  | d => (0,2)
  | e => (1,-1)
  | f => (0,1)
  | g => (1,1)
  | h => (-1,1)
def shift (t p : Square) : Square := (4*t.1+t.2+p.1,2*t.2+p.2)
def locate (t : Square) (i : Site) := shift t (pos i)
def rep (p : Square) : Square := ((p.1-p.2/2)%4,p.2%2)
def idx (p : Square) : Square := ((p.1-p.2/2)/4,p.2/2)

theorem unique (j : Square) (i : Site) (k : Square) (l : Site)
    (e : locate j i=locate k l) : j=k ∧ i=l := by
  have key (t : Square) (q : Square) : rep (shift t q) = rep q := by
    apply Prod.ext <;> simp only [rep,shift] <;> omega
  have v := congrArg rep e
  simp only [locate,key] at v
  have z : i=l := by
    cases i <;> cases l <;> simp [rep,pos] at v ⊢
  refine ⟨?_,z⟩
  subst l
  have u := congrArg Prod.fst e
  have w := congrArg Prod.snd e
  simp only [locate,shift] at u w
  apply Prod.ext <;> omega

theorem recompose (p : Square) : shift (idx p) (rep p)=p := by
  apply Prod.ext <;> simp only [shift,rep,idx] <;> omega

#print axioms goodBook
#print axioms unique
end Threats.Star

