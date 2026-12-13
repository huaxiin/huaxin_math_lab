import First
open Relay Relay.Mark
namespace StripBook.Attack

/-- Black has already occupied B. The proof below needs only the cells S
    to be free. It does not constrain any other cell of the position. -/
def requiresFree (S : List Nat) (p : Board Nat) := ∀ x ∈ S, p x = free
def Threat (F : Family) (B S : List Nat) : Prop :=
  ∀ I, Closed (bad F) I → ∀ p, I p → held B p → requiresFree S p → False
def unfilled (g B : List Nat) := g.filter (fun i => !(B.contains i))

theorem one {F : Family} {B g : List Nat} (mem : g ∈ F) (l : (unfilled g B).length ≤ 1) :
    Threat F B (unfilled g B) := by
  intro I c p hp stone clear
  have finish {q : Board Nat} (same : ∀ i, p i=black → q i=black)
      (others : held (unfilled g B) q) : held g q := by
    intro i hi
    by_cases r : i ∈ B
    · exact same i (stone i r)
    exact others i (by simp [unfilled,r,hi])
  cases t : unfilled g B with
  | nil => exact c.safe _ hp ⟨g,mem,finish (fun _ x => x) (by simp [t,held])⟩
  | cons a xs =>
    rw [t] at l
    have e : xs = [] := by simpa using l
    subst xs
    obtain ⟨q,hq,m⟩ := c.play p hp a (clear a (by simp [t]))
    refine c.safe q hq ⟨g,mem,finish m.keep ?_⟩
    intro i hi
    simp only [t,List.mem_singleton] at hi
    exact hi.symm ▸ m.attack

def support (b : Nat) (sets : Family) := b :: sets.flatten.eraseDups
def splits (b : Nat) (sets : Family) : Bool :=
  !sets.isEmpty && (sets.all (fun g => !(g.contains b))) &&
    ((sets.headD []).all fun x => sets.any fun g => !(g.contains x))

theorem escape {b : Nat} {sets : Family} (s : splits b sets = true) (w : Nat) :
    ∃ g ∈ sets, w ∉ g := by
  simp only [splits,Bool.and_eq_true,Bool.not_eq_true'] at s
  cases sets with
  | nil => simp at s
  | cons a xs =>
    by_cases h : w ∈ a
    · obtain ⟨g,hg,k⟩ := List.any_eq_true.mp (List.all_eq_true.mp s.2 w h)
      exact ⟨g,hg,by simpa using k⟩
    exact ⟨a,by simp,h⟩

theorem fork {F B b sets} (s : splits b sets = true)
    (steps : ∀ g ∈ sets, Threat F (b::B) g) :
    Threat F B (support b sets) := by
  intro I c p hp stone clear
  obtain ⟨q,hq,m⟩ := c.play p hp b (clear b (by simp [support]))
  have chosen : ∃ g ∈ sets, ∀ i ∈ g, ¬New p q i := by
    by_cases t : ∃ w, New p q w
    · obtain ⟨w,h⟩ := t
      obtain ⟨g,hg,off⟩ := escape s w
      exact ⟨g,hg,fun i hi k => off (m.unique i w k h ▸ hi)⟩
    obtain ⟨g,hg,_⟩ := escape s b
    exact ⟨g,hg,fun i _ k => t ⟨i,k⟩⟩
  obtain ⟨g,hg,nw⟩ := chosen
  refine steps g hg I c q hq ?_ ?_
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|t
    · exact m.attack
    exact m.keep i (stone i t)
  intro i hi
  have nf : b ∉ g := by
    simp only [splits,Bool.and_eq_true] at s
    simpa using List.all_eq_true.mp s.1.2 g hg
  have ne : i ≠ b := fun e => nf (e ▸ hi)
  have h := clear i (List.mem_cons_of_mem b (by
    have e := List.mem_flatten.mpr (show ∃ v ∈ sets, i ∈ v from ⟨g,hg,hi⟩)
    simpa using e))
  rcases m.rest i ne with r|r
  · exact r.trans h
  exact False.elim (nw i hi r)

inductive Tree where
  | tip (index : Nat)
  | move (b : Nat) (children : List Tree)
  | invalid

/- Parser output is untrusted. Every concrete tree is checked below. -/
def parse : Nat → List Nat → Tree × List Nat
  | 0, _ => (.invalid,[])
  | _+1, [] => (.invalid,[])
  | k+1, a::xs =>
    if a < 128 then (.tip a,xs) else
      let t := (List.range (a/128)).foldl (fun (p : List Tree × List Nat) _ =>
        let child := parse k p.2
        (child.1::p.1,child.2)) ([],xs)
      (.move (a%128) t.1,t.2)

def evalTree (F : Family) : Nat → List Nat → Tree → Option (List Nat)
  | 0,_,_ => none
  | _+1,_,.invalid => none
  | _+1,B,.tip i =>
    match F[i]? with
    | none => none
    | some g =>
      let r := unfilled g B
      if r.length ≤ 1 then some r else none
  | k+1,B,.move b kids =>
    let l := kids.map (evalTree F k (b::B))
    let sets := l.map (fun o => o.getD [])
    if l.all Option.isSome && splits b sets then some (support b sets) else none

theorem evalSound {F : Family} {B S : List Nat} {t : Tree} {k : Nat}
    (e : evalTree F k B t = some S) : Threat F B S := by
  induction k generalizing B S t with
  | zero => simp [evalTree] at e
  | succ k ih =>
    cases t with
    | invalid => simp [evalTree] at e
    | tip i =>
      rw [evalTree] at e
      cases m : F[i]? with
      | none => simp [m] at e
      | some g =>
        simp only [m] at e
        split at e
        · cases e
          exact one (List.mem_of_getElem? m) (by assumption)
        contradiction
    | move b l =>
      rw [evalTree] at e
      split at e
      · rename_i test
        cases e
        obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp test
        refine fork d ?_
        intro g hg
        obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hg
        have yes := List.all_eq_true.mp a o ho
        obtain ⟨v,_,eq⟩ := List.mem_map.mp ho
        cases o with
        | none => contradiction
        | some t => exact ih eq
      contradiction

def confirms (F : Family) (words : List Nat) : Bool :=
  let t := parse 40 words
  t.2.isEmpty && (evalTree F 40 [] t.1).isSome

theorem sound {F : Family} {words : List Nat} (e : confirms F words = true) : ¬ Wins F := by
  rintro ⟨I,c⟩
  unfold confirms at e
  have h := (Bool.and_eq_true_iff.mp e).2
  cases z : evalTree F 40 [] (parse 40 words).1 with
  | none => simp [z] at h
  | some S => exact evalSound z _ c _ c.empty (by simp [held]) (fun _ _ => rfl)

#print axioms sound
end StripBook.Attack

