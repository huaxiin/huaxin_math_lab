import Cut
open Relay
namespace Threats.Intervals
universe u
variable {X : Type u} {a b g l r : List X}
abbrev Pairs (X : Type u) := List (X × X)
def cells (s : Pairs X) := s.flatMap (fun e => [e.1,e.2])
def covers (s : Pairs X) (g : List X) :=
  ∃ e ∈ s, e.1 ∈ g ∧ e.2 ∈ g

structure Packing (l : List X) (s : Pairs X) : Prop where
  disjoint : (cells s).Nodup
  inside : cells s ⊆ l

def forever : List X → Pairs X
  | x::y::t => (x,y)::forever t
  | _ => []

theorem push {p : Pairs X} {x y : X} (l : List X)
    (n : (x::y::l).Nodup) (u : Packing l p) :
    Packing (x::y::l) ((x,y)::p) := by
  obtain ⟨dx,m⟩ := List.nodup_cons.mp n
  obtain ⟨dy,_⟩ := List.nodup_cons.mp m
  constructor
  · simp only [cells,List.flatMap_cons,List.cons_append,List.nil_append]
    exact List.nodup_cons.mpr ⟨fun h => dx ((List.mem_cons.mp h).elim
      (fun e => List.mem_cons.mpr (.inl e))
      (fun v => List.mem_cons_of_mem _ (u.inside v))),
      List.nodup_cons.mpr ⟨fun h => dy (u.inside h),u.disjoint⟩⟩
  intro i e
  simp only [cells,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at e ⊢
  exact e.imp_right (fun z => z.imp_right (fun k => u.inside k))

theorem join {p q : Pairs X} (n : (l++r).Nodup)
    (u : Packing l p) (v : Packing r q) :
    Packing (l++r) (p++q) := by
  obtain ⟨_,_,d⟩ := List.nodup_append.mp n
  have e : cells (p++q) = cells p ++ cells q := List.flatMap_append
  constructor
  · rw [e]
    exact List.nodup_append.mpr ⟨u.disjoint,v.disjoint,
      fun a i b j => d _ (u.inside i) _ (v.inside j)⟩
  intro i k
  rw [e] at k
  exact List.mem_append.mpr ((List.mem_append.mp k).imp (fun h => u.inside h) (fun h => v.inside h))

theorem periodic (l : List X) (d : l.Nodup) : Packing l (forever l) := by
  induction l using forever.induct with
  | case1 x y t ih =>
    rw [forever]
    exact push _ d (ih (List.nodup_cons.mp (List.nodup_cons.mp d).2).2)
  | case2 l h =>
    cases l with
    | nil => exact ⟨by simp [cells,forever],by simp [cells,forever]⟩
    | cons x l =>
      cases l with
      | nil => exact ⟨by simp [cells,forever],by simp [cells,forever]⟩
      | cons => exact False.elim (h _ _ _ rfl)

theorem begins (g b : List X) (n : 2 ≤ g.length) : covers (forever (g++b)) g := by
  cases g with
  | nil => simp at n
  | cons x g =>
    cases g with
    | nil => simp at n
    | cons y g => exact ⟨(x,y),by simp [forever],by simp⟩

theorem long (a b g : List X) (n : 3 ≤ g.length) :
    covers (forever (a++g++b)) g := by
  induction a using forever.induct with
  | case1 x y t ih =>
    obtain ⟨e,m,k⟩ := ih
    exact ⟨e,List.mem_cons_of_mem _ m,k⟩
  | case2 a h =>
    cases a with
    | nil => exact begins g b (by omega)
    | cons x t =>
      cases t with
      | cons => exact False.elim (h _ _ _ rfl)
      | nil =>
        cases g with
        | nil => simp at n
        | cons y g =>
          have u : 2 ≤ g.length := by simp at n; omega
          obtain ⟨e,m,v,w⟩ := begins g b u
          exact ⟨e,List.mem_cons_of_mem _ m,List.mem_cons_of_mem _ v,List.mem_cons_of_mem _ w⟩

theorem endClean {x : X} (dx : x ∉ l) (u : g <:+: (l++[x])) :
    ∃ z : List X, z <:+: l ∧ (∀ i, i ∈ z ↔ i ∈ g ∧ i≠x) := by
  classical
  let f := fun i => decide (i≠x)
  have t : l.filter f = l := List.filter_eq_self.mpr
    (fun i k => decide_eq_true (show i≠x from fun e => dx (e ▸ k)))
  refine ⟨g.filter f,?_,by simp [f]⟩
  have p := u.filter f
  rw [List.filter_append,t] at p
  simpa [show [x].filter f = [] by simp [f]] using p

theorem startClean {x : X} (dx : x ∉ r) (u : g <:+: (x::r)) :
    ∃ z : List X, z <:+: r ∧ (∀ i, i ∈ z ↔ i ∈ g ∧ i≠x) := by
  classical
  let f := fun i => decide (i≠x)
  have t : r.filter f = r := List.filter_eq_self.mpr
    (fun i k => decide_eq_true (show i≠x from fun e => dx (e ▸ k)))
  refine ⟨g.filter f,?_,by simp [f]⟩
  have p := u.filter f
  rw [List.filter_cons,t] at p
  simpa [f] using p

#print axioms periodic
#print axioms long
end Threats.Intervals

