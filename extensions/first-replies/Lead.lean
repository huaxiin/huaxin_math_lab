import SmallFrame
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {i j : Int}
variable {W : Player X S} {s r : X} {n : Nat}

/-- Black starts with lead, omits skip, then processes all other indices
    in increasing order. Before a recorded hit, all replies miss the eight. -/
inductive Scan (W : Player X S) (s : X) (o : Square) (d : Dir)
    (skip lead : Int) : Nat → X → Prop where
  | first (u : miss W s o d lead) :
      Scan W s o d skip lead 0 (W.next s (walk o d lead))
  | past {n : Nat} {r : X} (t : Scan W s o d skip lead n r)
      (k : (n:Int)=skip ∨ (n:Int)=lead) : Scan W s o d skip lead (n+1) r
  | play {n : Nat} {r : X} (t : Scan W s o d skip lead n r)
      (k : (n:Int)≠skip) (a : (n:Int)≠lead) (l : n≤5)
      (f : W.board r (walk o d n)=free) (z : miss W r o d n) :
        Scan W s o d skip lead (n+1) (W.next r (walk o d n))

theorem played (h : frame S o d) (e : empty8 (W.board s) o d)
    (y : 0≤j) (w : j≤5) (p : Scan W s o d i j n r) :
    ∀ l : Int, -1≤l → l≤6 →
    ((l=j ∨ (0≤l ∧ l<n ∧ l≠i)) → W.board r (walk o d l)=black) ∧
    (¬ (l=j ∨ (0≤l ∧ l<n ∧ l≠i)) → W.board r (walk o d l)=free) := by
  induction p with
  | first z =>
    intro l a b
    have t := W.legal s _ (h j (by omega) (by omega)) (e j (by omega) (by omega))
    by_cases q : l=j
    · subst l;exact ⟨fun _ => t.attack,fun o => by omega⟩
    have k := (t.rest _ (fun v => q (different (lane o d) l j v))).resolve_right (z l a b)
    exact ⟨fun _ => by omega,fun _ => k.trans (e l a b)⟩
  | @past m t _ k ih =>
    intro l a b
    have g := ih l a b
    exact ⟨fun c => g.1 (by omega),fun c => g.2 (by omega)⟩
  | @play m t _ k q _ f z ih =>
    intro l a b
    have u := W.legal t _ (h m (by omega) (by omega)) f
    by_cases l' : l=(m:Int)
    · subst l;exact ⟨fun _ => u.attack,fun c => by omega⟩
    have b' := (u.rest (walk o d l) (fun g => l' (different (lane o d) l m g))).resolve_right (z l a b)
    have a' := ih l a b
    rw [b']
    exact ⟨fun c => a'.1 (by omega),fun c => a'.2 (by omega)⟩

def firstIn (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  ∃ o, frame S o d ∧ empty8 (W.board s) o d ∧
    ∃ j : Int, 0≤j ∧ j≤5 ∧ x=walk o d j ∧ ¬miss W s o d j

def laterIn (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  ∃ o, frame S o d ∧ empty8 (W.board s) o d ∧
    ∃ i j : Int, 0≤i ∧ i≤5 ∧ 0≤j ∧ j≤5 ∧ j≠i ∧
    ∃ n : Nat, n≤5 ∧ (n:Int)≠i ∧ (n:Int)≠j ∧ x=walk o d n ∧
    ∃ r, Scan W s o d i j n r ∧ W.board r x=free ∧ ¬miss W r o d n

def live (W : Player X S) (s : X) (d : Dir) (x : Square) :=
  firstIn W s d x ∨ laterIn W s d x

theorem lead (h : frame S o d) (e : empty8 (W.board s) o d)
    (a : 0≤i) (b : i≤5) (y : 0≤j) (w : j≤5) (z : j≠i) :
    firstIn W s d (walk o d j) ∨
    ∃ k : Int, 0≤k ∧ k≤5 ∧ k≠i ∧ k≠j ∧ laterIn W s d (walk o d k) := by
  by_cases f : miss W s o d j
  · right
    apply Classical.byContradiction
    intro no
    have trace (n : Nat) (u : n≤6) : ∃ r, Scan W s o d i j n r := by
      induction n with
      | zero => exact ⟨_,.first f⟩
      | succ n ih =>
        obtain ⟨r,p⟩ := ih (by omega)
        by_cases l : (n:Int)=i ∨ (n:Int)=j
        · exact ⟨r,.past p l⟩
        have k := (played h e y w p n (by omega) (by omega)).2 (by omega)
        have m : miss W r o d n := by
          apply Classical.byContradiction
          intro q
          exact no ⟨n,by omega,by omega,by omega,by omega,o,h,e,i,j,a,b,y,w,z,n,
            by omega,by omega,by omega,rfl,r,p,k,q⟩
        exact ⟨_,.play p (by omega) (by omega) (by omega) k m⟩
    obtain ⟨r,p⟩ := trace 6 (by decide)
    have t := played h e y w p
    exact cannot W r h a b
      (fun l u v c => (t _ (by omega) (by omega)).1 (by omega))
      ((t _ (by omega) (by omega)).2 (by omega))
      ((t _ (by omega) (by omega)).2 (by omega))
      ((t _ (by omega) (by omega)).2 (by omega))
  exact .inl ⟨o,h,e,j,y,w,rfl,f⟩

#print axioms lead
end Threats.Test

