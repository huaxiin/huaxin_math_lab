import Contact
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {p : Table} {M : Square → Prop}
variable {d : Dir} {l : List Square} {q r : Board Square} {a : Int}

/-- An attack at a point with an incoming perpendicular arrow
    forces a reply off the attacked line. The perpendicular lines
    involved here are parallel and have remained empty. -/
theorem offLoaded (c : Closed (loss lines) I) (h : committed I M p false)
    (l : List Square) (n : l.Nodup) (line : ∀ x ∈ l, coord d x=a)
    (aim : ∀ x ∈ l, incoming p M (across d) x)
    (v : I q) (blank : ∀ x ∈ l, ∀ j, coord (across d) j=coord (across d) x → q j=free) :
    ∃ r, I r ∧ (∀ x ∈ l, r x=black) ∧ (∀ x, coord d x=a → x ∉ l → r x=q x) := by
  induction l generalizing q with
  | nil => exact ⟨_,v,by simp,fun _ _ _ => rfl⟩
  | cons x l ih =>
    have nx := List.nodup_cons.mp n
    have ax := line x List.mem_cons_self
    obtain ⟨w,b,t⟩ := c.play _ v _ (blank x List.mem_cons_self _ rfl)
    obtain ⟨j,z,u⟩ := alongTip h (aim x List.mem_cons_self) (blank x List.mem_cons_self) t b
    have off : coord d j≠a := by
      intro e
      have f := pointByTwo _ _ (acrossNe d) z (e.trans ax.symm)
      subst j
      cases t.attack.symm.trans u.2
    have clean (y) (m : y ∈ l) (i) (e : coord (across d) i=coord (across d) y) :
        w i=free := by
      have ne : coord (across d) x ≠ coord (across d) y := by
        intro r
        have e := pointByTwo _ _ (acrossNe d) r (ax.trans (line _ (List.mem_cons_of_mem _ m)).symm)
        exact nx.1 (e.symm ▸ m)
      rw [unchanged t u (fun d => ne (d ▸ e)) (fun d => ne (z.symm.trans (d ▸ e)))]
      exact blank _ (List.mem_cons_of_mem _ m) i e
    obtain ⟨r,i,s,e⟩ := ih nx.2 (fun y m => line y (List.mem_cons_of_mem _ m))
      (fun y m => aim y (List.mem_cons_of_mem _ m)) b clean
    refine ⟨r,i,?_,?_⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl | f
      · exact (e _ ax nx.1).trans t.attack
      exact s y f
    intro y g z
    have j : y≠x := fun e => z (List.mem_cons.mpr (.inl e))
    have k : y ∉ l := fun e => z (List.mem_cons_of_mem _ e)
    exact (e _ g k).trans (unchanged t u j (fun e => off (e ▸ g)))

theorem remove (c : Closed (loss lines) I) (h : committed I M p false)
    (n : l.Nodup) (line : ∀ x ∈ l, coord d x=a) :
    Stretch.stripped I (retain p M d) l := by
  classical
  let t (x) := M x ∧ cross p d x
  let s := l.filter (fun i => decide (t i))
  let z (x) := slash d ∧ incoming p M (across d) x
  let v := l.filter (fun i => decide (¬t i ∧ z i))
  have ks (x) : x ∈ s ↔ x ∈ l ∧ t x := by simp [s]
  have kv (x) : x ∈ v ↔ x ∈ l ∧ ¬t x ∧ z x := by simp [v]
  have ins (x) (m : x ∈ s) := line x ((ks x).mp m).1
  have inv (x) (m : x ∈ v) := line x ((kv x).mp m).1
  obtain ⟨q,b,g,f⟩ := fillExact c h (fun e => nomatch e) a s
    (n.sublist List.filter_sublist) ins (fun x m => ((ks x).mp m).2)
  have blank (x) (m : x ∈ v) (j) (u : coord (across d) j=coord (across d) x) :
      q j=free := by
    obtain ⟨_,n,t,_⟩ := (kv x).mp m
    apply f
    intro y i
    have w := ((ks y).mp i).2
    have ne : y≠x := fun p => n (p ▸ w)
    have k := (ins _ i).trans (inv _ m).symm
    exact ⟨fun b => ne (pointByTwo _ _ (acrossNe d) (b ▸ u) k),
      fun b => separated d t k ne (p.step _) (outside w.2) (b ▸ u)⟩
  obtain ⟨r,u,o,e⟩ := offLoaded c h v (n.sublist List.filter_sublist) inv
    (fun x j => ((kv x).mp j).2.2.2) b blank
  refine ⟨r,u,?_⟩
  intro x i
  constructor
  · rintro ⟨y,l⟩
    rw [e _ (line x i) (fun k => l ((kv x).mp k).2.2)]
    apply f
    intro j m
    have w := ((ks j).mp m).2
    exact ⟨fun r => y (r.symm ▸ w),fun b => outside w.2 ((ins j m).trans
      ((line x i).symm.trans (congrArg _ b)))⟩
  intro miss
  by_cases u : t x
  · exact (e _ (line x i) (fun k => ((kv x).mp k).2.1 u)).trans (g _ ((ks x).mpr ⟨i,u⟩))
  exact o _ ((kv x).mpr ⟨i,u,Classical.byContradiction fun j => miss ⟨u,j⟩⟩)

#print axioms offLoaded
#print axioms remove
end Threats.Density

