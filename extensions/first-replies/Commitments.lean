import FiveMoves
import FirstTable
open Relay Relay.Mark
namespace Threats.Arrow
open Correlation Program
variable {p : Table} {I : Board Square → Prop} {M : Square → Prop}
variable {bad : Board Square → Prop} {d : Dir} {pure : Bool}
variable {x y z : Square} {q r : Board Square}

/-- A commitment is only tested on M. For pure=false a black tip
    already present still has to be accounted for. -/
def committed (I : Board Square → Prop) (M : Square → Prop) (p : Table) (pure : Bool) :=
  ∀ q, I q → ∀ x, M x → q x=free → quiet p pure x q →
    ∃ r, I r ∧ Turn q x r ∧ New q r (p.tip x)

/-- Playing the tip of a no-white commitment requires an answer on
    the very same carrier, even if the tip is not itself committed. -/
theorem turnAtTip (h : committed I M p false) (m : M x) (f : q x=free)
    (a : quiet p false x q) (t : Turn q (p.tip x) r) (i : I r) :
    ∃ j, onRay p x j ∧ New q r j := by
  apply Classical.byContradiction
  intro none
  have w : quiet p false x r := by
    intro j u
    by_cases b : j=p.tip x
    · subst j
      simp [t.attack]
    have k := (t.rest _ b).resolve_right (fun e => none ⟨_,u,e⟩)
    rw [k]
    exact a j u
  have k := (t.rest x (p.step x).1).resolve_right (fun e => none ⟨_,rfl,e⟩)
  obtain ⟨_,_,_,v⟩ := h r i x m (k.trans f) w
  cases t.attack.symm.trans v.1

theorem turnsBack (c : Closed bad I) (h : committed I M p false)
    (u : M x) (m : M (p.tip x)) : p.arm (p.tip x) = p.arm x := by
  obtain ⟨r,i,b,t⟩ := h _ c.empty _ m rfl (fun _ _ => ⟨by simp,fun _ => rfl⟩)
  obtain ⟨j,v,a⟩ := turnAtTip h u rfl (fun _ _ => ⟨by simp,fun _ => rfl⟩) b i
  have e := b.unique _ _ a t
  subst j
  exact Classical.byContradiction fun ne => (p.step (p.tip x)).1
    (pointByTwo _ _ ne (p.inline _) ((p.inline _).symm.trans v))

theorem differentTips (c : Closed bad I) (h : committed I M p false)
    (u : M x) (v : M y) (k : coord d x=coord d y) (g : cross p d y)
    (n : x≠y) : p.tip x≠p.tip y := by
  intro eq
  obtain ⟨q,w,t⟩ := c.play _ c.empty (p.tip x) rfl
  obtain ⟨i,a,r⟩ := turnAtTip h u rfl (by intro j _; simp) t w
  have ty : Turn (fun _ => free) (p.tip y) q := eq ▸ t
  obtain ⟨j,b,s⟩ := turnAtTip h v rfl (by intro j _; simp) ty w
  have e := t.unique i j r s
  subst j
  have f := commonTip n k g eq _ a b
  subst i
  cases t.attack.symm.trans r.2

def oneToOne (p : Table) (M : Square → Prop) :=
  ∀ x, M x → ∀ y, M y → x≠y → p.tip x ≠ p.tip y

theorem obey (h : committed I M p pure) : conforms I M p.tip (onRay p) := by
  classical
  intro q a x m u _ w
  obtain ⟨r,i,t,e⟩ := h _ a x m u (fun i l => ⟨by simp [w i l],fun _ => w i l⟩)
  have same : write p.tip q x=r := by
    funext y
    by_cases yx : y=x
    · subst y
      simp [write,t.attack]
    by_cases ytip : y=p.tip x
    · subst y
      simp [write,e.2,(p.step x).1.symm]
    simp [write,yx,ytip,unchanged t e yx ytip]
  exact same.symm ▸ i

/-- Fill an arbitrary finite subset of transversely committed points
    before doing anything else. All other points on the line stay free. -/
theorem fillExact (c : Closed bad I) (h : committed I M p pure)
    (inj : pure=true → oneToOne p M) (a : Int)
    (s : List Square) (n : s.Nodup)
    (inside : ∀ x ∈ s, coord d x=a) (use : ∀ x ∈ s, M x ∧ cross p d x) :
    ∃ q, I q ∧ (∀ x ∈ s, q x=black) ∧
      (∀ z, (∀ x ∈ s, z≠x ∧ z≠p.tip x) → q z=free) := by
  have v : Flight p d s := by
    have l (x) (i : x ∈ s) (y) (j : y ∈ s) := (inside x i).trans (inside y j).symm
    refine ⟨l,fun x i => (use x i).2,?_⟩
    intro x i y j e
    cases pure
    · exact differentTips c h (use x i).1 (use y j).1 (l x i y j) (use y j).2 e
    exact inj rfl x (use x i).1 y (use y j).1 e
  obtain ⟨t,r,w⟩ := schedule v n
  have ord : t.Pairwise fun x y => ¬ onRay p y x ∧ ¬ onRay p y (p.tip x) := by
    apply withDistinct (r.symm.nodup n) w
    intro x i y j ne b
    exact ⟨offRay ne (v.line x (r.subset i) y (r.subset j)) (use y (r.subset j)).2,b⟩
  obtain ⟨q,iv,b,k⟩ := submit (obey h) (fun y => ⟨rfl,p.inline y⟩)
    (fun x i => (use x (r.subset i)).1) ord _ c.empty (fun _ _ _ _ => rfl)
  refine ⟨q,iv,fun x i => b _ (r.symm.subset i),?_⟩
  intro z f
  exact k _ (fun x m => f x (r.subset m))

theorem fill (c : Closed bad I) (h : committed I M p pure)
    (inj : pure=true → oneToOne p M) (a : Int)
    (s : List Square) (n : s.Nodup)
    (inside : ∀ x ∈ s, coord d x=a) (use : ∀ x ∈ s, M x ∧ cross p d x) :
    ∃ q, I q ∧ (∀ x ∈ s, q x=black) ∧
      (∀ x, coord d x=a → x ∉ s → q x=free) := by
  obtain ⟨q,iv,b,k⟩ := fillExact c h inj a s n inside use
  refine ⟨q,iv,b,?_⟩
  intro x m z
  apply k x
  intro y j
  refine ⟨fun r => z (r.symm ▸ j),?_⟩
  intro eq
  exact outside (use y j).2 ((inside y j).trans (eq ▸ m).symm)

#print axioms turnAtTip
#print axioms turnsBack
#print axioms fill
end Threats.Arrow

