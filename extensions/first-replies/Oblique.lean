import LockFork
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}
variable {o : Square} {r : Bool} {d : Dir} {a : Int}

def orth (d : Dir) := d=.hori ∨ d=.vert
def front (o : Square) (r : Bool) : Ray := ⟨o,.up,r⟩
def wing (o : Square) (r : Bool) (d : Dir) : Ray := ⟨o,d,!r⟩

theorem far (w : orth d) (o : Square) (r : Bool) (i : Int) (k : 2≤i)
    (p : Table) :
    let y := pos (front o r) i
    coord d y≠coord d o ∧ coord d (p.tip y)≠coord d o := by
  intro y
  have v := (p.step y).2
  generalize p.tip y=z at *
  unfold y at *
  rcases w with rfl | rfl <;> cases r <;>
    simp only [front,pos,coord,walk,Bool.false_eq_true,ite_true,ite_false] at v ⊢ <;>
    constructor <;> omega

theorem before (w : orth d) (o : Square) (r : Bool) (i j : Int) (a : 1≤i) (b : 2≤j)
    (p : Table) (u : cross p .up (pos (front o r) j)) :
    pre p (pos (wing o r d) i) (pos (front o r) j) := by
  let x := pos (wing o r d) i
  have v := (p.step x).2
  unfold x at v
  unfold pre onRay
  unfold cross at u
  generalize p.tip (pos (wing o r d) i)=z at *
  generalize p.arm (pos (front o r) j)=e at *
  rcases w with rfl | rfl <;> cases r <;> cases e <;>
    simp only [front,wing,pos,coord,walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] at v u ⊢ <;> first | exact False.elim (u rfl) | (constructor <;> omega)

theorem onlySpoiler (w : orth d) (o : Square) (r : Bool) (i : Int) (a : 1≤i)
    (p : Table) (u : cross p d (pos (wing o r d) i)) :
    let x := pos (wing o r d) i
    coord .up x≠coord .up o ∧
       (coord .up (p.tip x)=coord .up o → p.tip x=pos (front o r) (-1)) := by
  intro x
  have v := (p.step x).2
  have g : coord d x≠coord d (p.tip x) := outside u
  generalize p.tip x=z at *
  unfold x at *
  rcases w with rfl | rfl <;> cases r <;>
    simp only [front,wing,pos,coord,walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,ne_eq,Prod.ext_iff] at v g ⊢ <;> constructor <;> first | omega | (intro h;constructor <;> omega)

theorem forcedTip (u : Closed (loss lines) I) (v : committed I M p true)
    (j : oneToOne p M) (w : orth d) (h : four p M (wing o r d) a)
    (k : four p M (front o r) 1) :
    ∃ i, 1≤i ∧ i≤5 ∧ M (pos (wing o r d) i) ∧
      p.tip (pos (wing o r d) i)=pos (front o r) (-1) := by
  apply Classical.byContradiction
  intro none
  have ne : d≠.up := by rcases w with rfl|rfl <;> simp
  apply clashFour u v j h k rfl ne
  · intro x l y q
    have b := (status k q).2
    obtain ⟨i,f,rfl⟩ := l
    obtain ⟨z,⟨a,c,n⟩,rfl⟩ := q
    exact before w o r i z f.1 (by omega) p b
  · intro y q
    obtain ⟨z,⟨a,c,n⟩,rfl⟩ := q
    exact far w o r z (by omega) p
  intro x l
  have b := status h l
  obtain ⟨i,f,rfl⟩ := l
  have m := onlySpoiler w o r i f.1 p b.2
  exact ⟨m.1,fun e => none ⟨i,f.1,f.2.1,b.1,m.2 e⟩⟩

#print axioms forcedTip
end Threats.Density

