import Bifurcate
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet Program
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}
variable {q r : Board Square} {s t : Ray} {a b : Int}

def clearOf (p : Table) (s : Ray) (t : Ray) (b : Int) :=
  ∀ y, uses t b y → coord s.d y≠coord s.d s.base ∧ coord s.d (p.tip y)≠coord s.d s.base

theorem preparedTwo (h : four p M s a)
    (c : clearOf p s t b)
    (full : ∀ x, uses s a x → q x=black)
    (clean : ∀ z, (∀ x, uses s a x ∨ uses t b x → z≠x ∧ z≠p.tip x) → q z=free) : live s a q := by
  have f (i) (w : ¬chosen a i) : q (pos s i)=free := by
    apply clean
    intro y u
    rcases u with v|v
    · have r := (status h v).2
      obtain ⟨j,k,rfl⟩ := v
      exact ⟨fun e => w ((different s _ _ e).symm ▸ k),
        fun e => outside r ((same s j).trans ((same s i).symm.trans (congrArg _ e)))⟩
    have k := c _ v
    exact ⟨fun e => k.1 (e ▸ same s i),fun e => k.2 (e ▸ same s i)⟩
  exact ⟨by rw [← zero s];exact f 0 (by unfold chosen;omega),
    fun i w => full _ ⟨i,w,rfl⟩,f _ (by unfold chosen;omega),f _ (by unfold chosen;omega),
      f _ (by unfold chosen;omega)⟩

theorem clashFour (u : Closed (loss lines) I) (v : committed I M p true)
    (j : oneToOne p M) (h : four p M s a) (k : four p M t b)
    (e : t.base=s.base) (d : s.d≠t.d)
    (ord : ∀ x, uses s a x → ∀ y, uses t b y → pre p x y)
    (cs : clearOf p s t b) (ct : clearOf p t s a) : False := by
  obtain ⟨l,f,r⟩ := orderedFour h j
  obtain ⟨m,g,w⟩ := orderedFour k j
  have order : (l++m).Pairwise (pre p) :=
    List.pairwise_append.mpr ⟨r,w,fun x i y z => ord _ ((f _).mp i) _ ((g _).mp z)⟩
  have all (x) : x ∈ l++m ↔ uses s a x ∨ uses t b x := by simp only [List.mem_append,f,g]
  have marked (x) (i : x ∈ l++m) : M x :=
    ((all x).mp i).elim (fun b => (status h b).1) (fun b => (status k b).1)
  obtain ⟨q,n,B,L⟩ := submit (obey v) (fun x => ⟨rfl,p.inline x⟩) marked order _ u.empty
    (fun _ _ _ _ => rfl)
  have left : live s a q :=
    preparedTwo h cs (fun x i => B x ((all x).mpr (.inl i)))
      (fun z y => L z (fun x i => y x ((all x).mp i)))
  have right : live t b q :=
    preparedTwo k ct (fun x i => B x ((all x).mpr (.inr i)))
      (fun z y => L z (fun x i => y x ((all x).mp i).symm))
  obtain ⟨o,i,T⟩ := u.play _ n _ left.1
  obtain ⟨x,p0,j⟩ := priority u left h.1 h.2.1 T i
  obtain ⟨y,p1,g⟩ := priority u right k.1 k.2.1 (e.symm ▸ T : Turn q t.base o) i
  have eq := T.unique _ _ p0 p1
  subst y
  rw [e] at g
  have z := pointByTwo _ _ d j g
  subst x
  cases T.attack.symm.trans p0.2

#print axioms clashFour
end Threats.Density

