import Book
import StripGeometry
open Relay Relay.Mark
namespace StripBook

abbrev Cell := Int × Fin 27

def grid (p : Board Cell) : StripGeometry.Board :=
  fun x y => ∃ t : Fin 27, y = (t.val : Int) ∧ p (x,t) = black

def encode (c : Cell) : Int × Nat := (c.1 / 4,(c.1 % 4).toNat + 4*c.2.val)

theorem unique (i j : Cell) (h : encode i = encode j) : i = j := by
  rcases i with ⟨x,i⟩
  rcases j with ⟨y,j⟩
  simp only [encode,Prod.mk.injEq] at h
  have xeq : x = y := by omega
  have ieq : i = j := Fin.ext (by omega)
  rw [xeq,ieq]

theorem locate (p : Board (Int × Nat)) (k x y : Int) (hx : StripGeometry.inside 4 x)
    (h : StripGeometry.tile (grid (p ∘ encode)) k x y) :
    StripGeometry.inside 27 y ∧ p (k,x.toNat + 4*y.toNat) = black := by
  obtain ⟨a,rfl,r⟩ := h
  unfold StripGeometry.inside at *
  have e : encode (4*k+x,a) = (k,x.toNat + 4*((a.val : Int).toNat)) := by
    simp only [encode,Prod.mk.injEq]
    constructor <;> omega
  exact ⟨by omega,by simpa only [Function.comp_apply,e] using r⟩

theorem onTile (p : Board (Int × Nat)) (k : Int)
    (no : ¬ bad (tile 27) (fun i => p (k,i))) :
    StripGeometry.FourSafe (StripGeometry.tile (grid (p ∘ encode)) k) := by
  constructor
  · intro y d hd line
    have run (i : Nat) (hi : i<4) :=
      locate p k i (y+d*i) (by unfold StripGeometry.inside; omega)
         (line i (by unfold StripGeometry.inside; omega))
    have lo := (run 0 (by decide)).1
    have up := (run 3 (by decide)).1
    unfold StripGeometry.inside at lo up
    have make (f : Nat → Nat) (mem : ((List.range 4).map (fun i => i + 4*f i)) ∈ tile 27)
        (eq : ∀ i : Nat, i < 4 → (y + d*i).toNat = f i) : False := by
      apply no
      refine ⟨_,mem,?_⟩
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have a := List.mem_range.mp hi
      simpa only [Int.toNat_natCast,eq i a] using (run i a).2
    rcases hd with e|e|e <;> subst d <;> simp at lo up
    · apply make (fun i => (y-3).toNat + 3 - i)
      · simp only [tile,List.mem_append]
        exact .inl (.inr (List.mem_map.mpr ⟨(y-3).toNat,List.mem_range.mpr (by omega),rfl⟩))
      · intro i hi; simp; omega
    · apply make (fun _ => y.toNat)
      · simp only [tile,List.mem_append]
        exact .inl (.inl (.inl (List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr (by omega),rfl⟩)))
      · intro i hi; simp
    · apply make (fun i => y.toNat + i)
      · simp only [tile,List.mem_append]
        exact .inl (.inl (.inr (List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr (by omega),rfl⟩)))
      · intro i hi; simp; omega
  · intro x y hx line
    have run (i : Nat) (hi : i<7) :=
      locate p k x (y+i) hx (line i (by unfold StripGeometry.inside; omega))
    have lo := (run 0 (by decide)).1
    have up := (run 6 (by decide)).1
    unfold StripGeometry.inside at lo up hx
    apply no
    let g := (List.range 7).map fun i => x.toNat + 4*(y.toNat+i)
    refine ⟨g,?_,?_⟩
    · unfold tile
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨x.toNat,List.mem_range.mpr (by omega),List.mem_map.mpr
          ⟨y.toNat,List.mem_range.mpr (by omega),rfl⟩⟩))
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      have r := (run i (List.mem_range.mp hi)).2
      rwa [show (y + (i : Int)).toNat = y.toNat+i by omega] at r

def unsafeStrip (p : Board Cell) : Prop := ¬ StripGeometry.StripSafe (grid p)

theorem monotone : BlackMono unsafeStrip := by
  intro p q le u v
  have move (x y) (h : grid p x y) : grid q x y := by
    obtain ⟨t,ht,b⟩ := h
    exact ⟨t,ht,le _ b⟩
  exact u ⟨fun x y d hd run => v.across x y d hd (fun i hi => move _ _ (run i hi)),
    fun x y run => v.vertical x y (fun i hi => move _ _ (run i hi))⟩

def RealDefense : Prop :=
  ∃ I : Board Cell → Prop, I (fun _ => free) ∧
    (∀ p, I p → StripGeometry.StripSafe (grid p)) ∧
    (∀ p, I p → ∀ x, p x = free → ∃ q, I q ∧ Full p x q)

theorem finish (h : Wins (tile 27)) : RealDefense := by
  have cells : Defends unsafeStrip := by
    refine restrict encode unique ?_
      (simultaneous (fun _ : Int => bad (tile 27)) (fun _ => h))
    intro p u
    apply Classical.byContradiction
    intro no
    exact u (StripGeometry.seven _ (fun k => onTile p k (fun e => no ⟨k,e⟩)))
  obtain ⟨I,i,hp,t⟩ := noPass monotone cells
  exact ⟨I,i,fun p a => Classical.byContradiction (hp p a),t⟩

#print axioms finish
end StripBook

