import Running
open Relay Relay.Mark
namespace Threats.Speed
open Arrow Correlation Short
variable {S : Square → Prop} {p : Table} {pure : Bool}
variable {q r : Board Square} {t n : Nat} {x y z : Square} {g : List Square}

variable {d e : Dir} {c a b : Int}

def posn (d : Dir) (x : Square) : Int :=
  match d with
  | .hori => x.1
  | _ => x.2

def atPos (d : Dir) (c i : Int) : Square :=
  match d with
  | .hori => (i,c)
  | .vert => (c,i)
  | .up => (c+i,i)
  | .down => (c-i,i)

theorem reference (d c i) : coord d (atPos d c i)=c ∧ posn d (atPos d c i)=i := by
  cases d <;> simp [atPos,coord,posn]

def geo (d : Dir) (c a : Int) (g : List Square) :=
  ∀ i, i∈g ↔ coord d i=c ∧ a ≤ posn d i ∧ posn d i ≤ a+6

theorem mem (v : geo d c a g) (u : a≤b) (w : b≤a+6) : atPos d c b ∈ g :=
  (v _).mpr (by rw [(reference d c b).1,(reference d c b).2];exact ⟨rfl,u,w⟩)

theorem fromPixel {f : Int → Square} (i : Int) (a : 0≤i) (b : i<7)
    (e : f i=x) : x ∈ pixels f :=
  List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg a];exact e⟩

set_option maxHeartbeats 1200000 in
theorem form (w : lines g) : ∃ d c a, geo d c a g := by
  rcases w with ⟨x,y,t,u,rfl⟩|⟨x,y,rfl⟩
  · rcases u with rfl|rfl|rfl
    · refine ⟨.down,x+y,y-6,?_⟩
      intro i
      simp only [coord,posn]
      constructor
      · intro k
        obtain ⟨j,l,m,rfl⟩ := indexOfPixel k
        dsimp;omega
      rintro ⟨e,l,m⟩
      apply fromPixel (y-i.2) (by omega) (by omega)
      apply Prod.ext <;> dsimp <;> omega
    · refine ⟨.hori,y,x,?_⟩
      intro i
      simp only [coord,posn]
      constructor
      · intro k
        obtain ⟨j,l,m,rfl⟩ := indexOfPixel k
        dsimp;omega
      rintro ⟨e,l,m⟩
      apply fromPixel (i.1-x) (by omega) (by omega)
      apply Prod.ext <;> dsimp <;> omega
    refine ⟨.up,x-y,y,?_⟩
    intro i
    simp only [coord,posn]
    constructor
    · intro k
      obtain ⟨j,l,m,rfl⟩ := indexOfPixel k
      dsimp;omega
    rintro ⟨e,l,m⟩
    apply fromPixel (i.2-y) (by omega) (by omega)
    apply Prod.ext <;> dsimp <;> omega
  refine ⟨.vert,x,y,?_⟩
  intro i
  simp only [coord,posn]
  constructor
  · intro k
    obtain ⟨j,l,m,rfl⟩ := indexOfPixel k
    dsimp;omega
  rintro ⟨e,l,m⟩
  apply fromPixel (i.2-y) (by omega) (by omega)
  apply Prod.ext <;> dsimp <;> omega

def pair (q : Board Square) :=
  ∃ i j, q i=black ∧ q j=black ∧ i≠j

theorem collinear (v : pair q) (u : candidate S q g) (k : geo d c a g)
    {h} (w : candidate S q h) : ∃ b, geo d c b h := by
  obtain ⟨e,c',b,t⟩ := form w.1.1
  obtain ⟨i,j,iv,jv,n⟩ := v
  have r := ((k _).mp (u.2.1 i iv)).1
  have s := ((t _).mp (w.2.1 i iv)).1
  have m : d=e := by
    apply Classical.byContradiction
    intro f
    exact n (pointByTwo d e f
      (r.trans ((k _).mp (u.2.1 j jv)).1.symm)
      (s.trans ((t _).mp (w.2.1 j jv)).1.symm))
  subst e
  have := r.symm.trans s
  rw [this]
  exact ⟨b,t⟩

theorem uniform (v : pair q) (u : candidate S q g) (k : geo d c a g)
    (b : Int) (l : ∀ h, candidate S q h → ∀ m, geo d c m h → m=b) : lone S q := by
  intro h w h' w' i m
  obtain ⟨i₁,a₁⟩ := collinear v u k w
  obtain ⟨i₂,a₂⟩ := collinear v u k w'
  have r := (l _ w _ a₁).trans (l _ w' _ a₂).symm
  subst i₂
  exact (a₂ i).mpr ((a₁ i).mp m)

theorem endAt (v : pair q) (u : candidate S q g) (k : geo d c a g)
    (b : q z=black) (w : S (atPos d c (posn d z+1)) → q (atPos d c (posn d z+1))=white) :
    lone S q := by
  apply uniform v u k (posn d z-6)
  intro h j m e
  obtain ⟨_,l,r⟩ := (e _).mp (j.2.1 z b)
  by_cases s : posn d z+1≤m+6
  · have f := mem e (by omega) s
    exact (j.2.2 _ f (w (j.1.2 _ f))).elim
  omega

def east (x : Square) : Square := (x.1+1,x.2)

theorem stripLone (v : pair q) (b : q z=black) (w : q (east z)=white) :
    lone (strip 7) q := by
  by_cases r : ∃ h, candidate (strip 7) q h
  · obtain ⟨h,u⟩ := r
    obtain ⟨d,c,a,k⟩ := form u.1.1
    by_cases hor : d=Dir.hori
    · subst d
      have e := ((k _).mp (u.2.1 _ b)).1
      subst c
      exact endAt v u k b (fun _ => w)
    apply uniform v u k 0
    intro g j m t
    obtain ⟨l,_⟩ := j.1.2 _ (mem t (Int.le_refl m) (by omega))
    obtain ⟨_,s⟩ := j.1.2 _ (mem t (b:=m+6) (by omega) (Int.le_refl _))
    cases d <;> first | contradiction | (simp only [atPos] at l s;omega)
  exact fun g j => (r ⟨g,j⟩).elim

#print axioms stripLone
end Threats.Speed

