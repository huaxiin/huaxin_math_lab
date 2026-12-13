import Critical
open Relay Relay.Mark
namespace Threats.Force
open Correlation
universe u v
variable {X : Type u}

def Tip (q : Board X) (g : List X) (y : X) : Prop :=
    ∀ z ∈ g, z≠y → q z=black

theorem mustWhite {L : List X → Prop} {I : Board X → Prop}
    (h : Closed (loss L) I) {q} (v : I q) {g} (m : L g) {y} (t : Tip q g y) :
    q y=white := by
  classical
  cases e : q y with
  | white => rfl
  | black =>
    apply False.elim (h.safe q v _)
    exact ⟨g,m,fun z a => if k : z=y then k.symm ▸ e else t z a k⟩
  | free =>
    obtain ⟨r,w,p⟩ := h.play _ v y e
    apply False.elim (h.safe r w _)
    exact ⟨g,m,fun z a => if k : z=y then k.symm ▸ p.attack else keeps p z (t z a k)⟩

structure Task (X : Type u) where
  x : X
  y : X
  g : List X
structure Fork (X : Type u) where
  center : X
  left : X
  right : X
  up : List X
  down : List X

variable [DecidableEq X]
def following (p : Board X) (t : Task X) (z : X) : Mark :=
  if z=t.x then black else if z=t.y then white else p z

def demand (p : Board X) (x y : X) (g : List X) : Bool :=
  p x==free && p y==free && g.all fun z => z==x || z==y || p z==black

def clean (p : Board X) (f : Fork X) : List (Task X) → Bool
  | [] => f.left != f.right && demand p f.center f.left f.up &&
      demand p f.center f.right f.down
  | t::ts => demand p t.x t.y t.g && clean (following p t) f ts

def needed (f : Fork X) (ts : List (Task X)) := ts.map Task.g ++ [f.up,f.down]

theorem both {a b : Bool} (h : a && b) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem applies {p q : Board X} {x y : X} {g : List X} (l : Turn p x q)
    (r : demand p x y g) : Tip q g y := by
  intro z m n
  have h := List.all_eq_true.mp (both r).2 z m
  by_cases e : z=x
  · exact e.symm ▸ l.attack
  exact keeps l z (by simpa [n,e] using h)

theorem attack {L : List X → Prop} {I : Board X → Prop}
    (h : Closed (loss L) I) (f : Fork X) (ts : List (Task X))
    (inside : ∀ g ∈ needed f ts, L g)
    {p : Board X} (v : I p) (r : clean p f ts) : False := by
  induction ts generalizing p with
  | nil =>
    simp only [clean,Bool.and_eq_true,bne_iff_ne] at r
    obtain ⟨q,w,l⟩ := h.play _ v f.center (eq_of_beq (both
      (both r.1.2).1).1)
    have c := mustWhite h w (inside f.up (by simp [needed])) (applies l r.1.2)
    have d := mustWhite h w (inside f.down (by simp [needed])) (applies l r.2)
    exact r.1.1 (l.unique _ _ ⟨eq_of_beq (both
      (both r.1.2).1).2,c⟩ ⟨eq_of_beq (both
      (both r.2).1).2,d⟩)
  | cons t ts ih =>
    obtain ⟨a,b⟩ := both (show demand p t.x t.y t.g && clean (following p t) f ts from r)
    obtain ⟨e,u⟩ := both (both a).1
    obtain ⟨q,w,l⟩ := h.play _ v t.x (eq_of_beq e)
    have c := mustWhite h w (inside t.g (by simp [needed])) (applies l a)
    have eq : q = following p t := by
      funext z
      by_cases m : z=t.x
      · subst z; simp [following,l.attack]
      by_cases n : z=t.y
      · subst z; simp [following,m,c]
      have r0 := (l.rest z m).resolve_right
        (fun j => n (l.unique _ _ j ⟨eq_of_beq u,c⟩))
      simp [following,m,n,r0]
    exact ih (fun g hg => inside g (by simp [needed] at hg ⊢; exact .inr hg))
      (eq ▸ w) b

theorem impossible (f : Fork X) (ts : List (Task X))
    (r : clean (fun _ => free) f ts) :
    ¬ Defends (loss (fun g => g ∈ needed f ts)) := by
  rintro ⟨I,h⟩
  exact attack h f ts (fun _ a => a) h.empty r

#print axioms impossible
end Threats.Force

