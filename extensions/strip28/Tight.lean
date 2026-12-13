import Series
import Attack
open Relay Relay.Mark
namespace StripBook.Higher

/-- Guard the two specified (actual) ends of one ordinary four-column
    piece. The second argument denotes the physical upper face. -/
def doubleGoals (m : Nat) (a b : Face) : Family :=
  tile m ++ face a ++ (face b).map (fun g => g.map (revRow m))

theorem Link.double {m : Nat} {a b : Face} (x : Link a b m) :
    Wins (doubleGoals m a b.bar) := by
  obtain ⟨I,c⟩ := x.win
  refine ⟨I,c.empty,?_,c.play⟩
  rintro p hp ⟨g,hg,t⟩
  apply c.safe p hp
  rcases List.mem_append.mp hg with l|r
  · rcases List.mem_append.mp l with k|k
    · exact .inl ⟨g,k,t⟩
    exact .inr (.inl ⟨g,k,t⟩)
  obtain ⟨h,e,rfl⟩ := List.mem_map.mp r
  exact .inr (.inr ⟨h,e,fun i hi => t _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩)

theorem reduceBad {F G : Family} {p : Board Nat}
    (w : easier F G = true) (t : bad F p) : bad G p := by
  obtain ⟨g,hg,s⟩ := t
  obtain ⟨e,he,v⟩ := List.any_eq_true.mp (List.all_eq_true.mp w _ hg)
  exact ⟨e,he,fun i hi => s i (by simpa using List.all_eq_true.mp v i hi)⟩

theorem Link.relaxBoth {m : Nat} {a b i j : Face} (x : Link a b m)
    (vi : i.ok) (vj : j.ok) (e : easier (face i) (face a) = true)
    (f : easier (face j) (face b.bar) = true) : Link i j.bar m := by
  obtain ⟨I,c⟩ := x.win
  refine ⟨vi,Face.barOk vj,x.size,I,c.empty,?_,c.play⟩
  intro p hp h
  apply c.safe p hp
  rcases h with t|t|t
  · exact .inl t
  · exact .inr (.inl (reduceBad e t))
  rw [Face.involutive vj] at t
  exact .inr (.inr (reduceBad f t))

namespace Short
def entry (i : Nat) := (states[i]?).getD standard
def weakest := [24,29,48,53,54,57,59,63,65].map entry
def okTest (u : Face) : Bool :=
  (List.range 4).all fun i => decide (2 ≤ u.height i ∧ u.height i ≤ 6)
def famTest : Bool := states.all (fun x =>
    (states.any (fun y => decide (y=x.bar))) &&
    weakest.any (fun i => okTest i && easier (face i) (face x)))
theorem family : famTest = true := by native_decide

theorem chooseWeak {u : Face} (h : u ∈ states) :
    u.bar ∈ states ∧ ∃ v ∈ weakest, v.ok ∧ easier (face v) (face u) = true := by
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp family u h)
  obtain ⟨y,hy,ey⟩ := List.any_eq_true.mp c
  obtain ⟨v,hv,t⟩ := List.any_eq_true.mp d
  obtain ⟨vt,b⟩ := Bool.and_eq_true_iff.mp t
  refine ⟨(of_decide_eq_true ey) ▸ hy,v,hv,?_,b⟩
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp vt _ (List.mem_range.mpr hi))

structure Ref where
  h : Nat
  a : Face
  b : Face
  data : List Nat

def read : List Nat → Ref
  | h::i::j::t => ⟨h,entry i,entry j,t⟩
  | _ => ⟨0,standard,standard,[]⟩
def records := (readLines (include_str "support.dat")).map read
def checkOne (r : Ref) := Attack.confirms (doubleGoals r.h r.a r.b) r.data
def matchesPair (m : Nat) (a b : Face) (r : Ref) :=
  decide (m=r.h) &&
    (decide (r.a=a ∧ r.b=b) || decide (r.a=a.mirror ∧ r.b=b.mirror) ||
      decide (r.a=b ∧ r.b=a) || decide (r.a=b.mirror ∧ r.b=a.mirror))
def levels : List Nat := [6,7,8,9,10]
def coverAll (db : List Ref) :=
  levels.all fun h => weakest.all fun a => weakest.all fun b => db.any (matchesPair h a b)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
theorem readOK : records.all checkOne = true := by native_decide
theorem full : coverAll records = true := by native_decide

theorem exclusion {m : Nat} {i j : Face} (hm : m ∈ levels)
    (w : i ∈ weakest) (z : j ∈ weakest) (vj : j.ok) : ¬ Link i j.bar m := by
  intro link
  have someRecord := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp full m hm) i w) j z
  obtain ⟨r,hr,t⟩ := List.any_eq_true.mp someRecord
  have no : ¬ Wins (doubleGoals r.h r.a r.b) :=
    Attack.sound (List.all_eq_true.mp readOK r hr)
  apply no
  have c : m=r.h ∧ ((r.a=i ∧ r.b=j) ∨ (r.a=i.mirror ∧ r.b=j.mirror) ∨
      (r.a=j ∧ r.b=i) ∨ (r.a=j.mirror ∧ r.b=i.mirror)) := by
    simpa [matchesPair,or_assoc] using t
  rw [← c.1]
  have rev := link.reverse
  rw [Face.involutive vj] at rev
  rcases c.2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · simpa only [Face.involutive vj] using link.double
  · have h : Wins (doubleGoals m i.mirror j.bar.bar.mirror) := link.mirror.double
    rwa [Face.involutive vj] at h
  · simpa only [Face.involutive link.start] using rev.double
  have h : Wins (doubleGoals m j.mirror i.bar.bar.mirror) := rev.mirror.double
  rwa [Face.involutive link.start] at h

theorem minimum {m : Nat} {u v : Face} (hu : u ∈ states) (hv : v ∈ states)
    (a : Link u v m) : 11 ≤ m := by
  have size := a.size
  by_cases t : 11 ≤ m
  · exact t
  have hm : m ∈ levels := by simp [levels];omega
  obtain ⟨i,wi,vi,ei⟩ := (chooseWeak hu).2
  obtain ⟨j,wj,vj,ej⟩ := (chooseWeak (chooseWeak hv).1).2
  exact False.elim (exclusion hm wi wj vj (a.relaxBoth vi vj ei ej))

theorem sandwiched {m : Nat} {u v : Face}
    (p : Ready u.bar) (q : Ready v) (a : Link u v m) : 11 ≤ m := by
  have t : Path u v := ⟨m,a⟩
  exact minimum (t.ready.label p a.start) (q.label t.reverse.ready a.stop) a

#print axioms minimum
#print axioms sandwiched
end Short
end StripBook.Higher

