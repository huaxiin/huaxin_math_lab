import ArrowEnds
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation
variable {p : Table} {d : Dir} {s : List Square}

def ordered (p : Table) (s : List Square) :=
  s.Pairwise fun x y => ¬ onRay p y (p.tip x)

theorem subset {t : List Square} (v : Flight p d s) (a : t ⊆ s) : Flight p d t :=
  ⟨fun x m y h => v.line x (a m) y (a h),fun x m => v.cuts x (a m),
   fun x m y h => v.tips x (a m) y (a h)⟩

/-- Schedule as many simultaneous off-line replies as desired.  An
    earlier reply never lies on a later point's proposed reply line. -/
theorem schedule (v : Flight p d s) (w : s.Nodup) :
    ∃ t, t.Perm s ∧ ordered p t := by
  induction len : s.length using Nat.strongRecOn generalizing s with
  | ind k ih =>
    by_cases e : s=[]
    · subst s
      exact ⟨[],List.Perm.refl _,List.Pairwise.nil⟩
    obtain ⟨x,m,h⟩ := endpoint e v
    have lt : (s.erase x).length < k := by
      rw [List.length_erase_of_mem m]
      have r := List.length_pos_of_mem m
      omega
    have sub : s.erase x ⊆ s := fun {_} u => List.mem_of_mem_erase u
    obtain ⟨t,perm,ok⟩ := ih _ lt (subset v sub) (w.erase x) rfl
    have apart (y) (z : y ∈ t) : x≠y := by
      intro a
      subst y
      exact List.Nodup.not_mem_erase w (perm.subset z)
    have equivalent := (perm.cons x).trans (List.perm_cons_erase m).symm
    rcases h with b|b
    · exact ⟨x::t,equivalent,List.pairwise_cons.mpr
        ⟨fun y z => b y (sub (perm.subset z)) (apart y z),ok⟩⟩
    refine ⟨t ++ [x],(List.perm_append_comm (l₁:=t) (l₂:=[x])).trans equivalent,?_⟩
    refine List.pairwise_append.mpr ⟨ok,by simp,?_⟩
    intro y z i u
    obtain rfl := List.mem_singleton.mp u
    exact b y (sub (perm.subset z)) (apart y z)

theorem offRay {x y : Square} (n : x≠y)
    (a : coord d x=coord d y) (k : cross p d y) : ¬ onRay p y x := by
  intro e
  exact n (pointByTwo _ _ k (Eq.symm e) a)

theorem commonTip {x y : Square} (n : x≠y)
    (a : coord d x=coord d y) (k : cross p d y) (e : p.tip x=p.tip y)
    (z : Square) (u : onRay p x z) (v : onRay p y z) : z=p.tip x := by
  have r : p.arm x ≠ p.arm y := by
    intro s
    apply offRay n a k
    have i := p.inline x
    rw [s,e] at i
    exact (p.inline y).trans i.symm
  apply pointByTwo _ _ r
  · exact (Eq.symm u).trans (p.inline x)
  rw [e]
  exact (Eq.symm v).trans (p.inline y)

#print axioms schedule
#print axioms commonTip
end Threats.Arrow

