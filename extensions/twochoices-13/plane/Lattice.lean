import Windows
import Spokes
namespace Flex.Grid.Patch
open Board Window
variable {r : Nat} {P : Patch r} {A : P.Protect} {c k j i l : Nat} {x a b w : Pt}

theorem triangle (kx : (frame A c).L k x) (ka : (frame A c).L k a)
    (jx : (frame A c).L j x) (jb : (frame A c).L j b)
    (ia : (frame A c).L i a) (ib : (frame A c).L i b)
    (n : x≠a) (v : ¬(frame A c).L k b) : (P.w k).dir ≠ (P.w j).dir := by
  intro e
  have miss : ¬(P.w k).covers r b := fun m => v ⟨kx.1,jb.2.1,m⟩
  have s : tag (P.w k).dir b=(P.w k).fixed := by
    rw [←kx.2.2.1,e]
    exact jb.2.2.1.trans jx.2.2.1.symm
  have m := (P.grouped.mp kx.1).2
  have f := Window.endpoint (m.trans (P.grouped.mp jx.1).2.symm)
    miss s kx.2.2 jx.2.2 jb.2.2
  have g := Window.endpoint (m.trans (P.grouped.mp ia.1).2.symm)
    miss s ka.2.2 ia.2.2 ib.2.2
  apply n
  apply sameAxis (kx.2.2.1.trans ka.2.2.1.symm)
  omega

theorem differentThree (kj : k≠j) (kx : (frame A c).L k x) (jx : (frame A c).L j x)
    (d : (frame A c).Ray k j x w i) :
    (P.w k).dir ≠ (P.w j).dir ∧ (P.w k).dir ≠ (P.w i).dir ∧ (P.w j).dir ≠ (P.w i).dir := by
  obtain ⟨a,ia,ka,xa⟩ := d.first
  obtain ⟨b,ib,jb,xb⟩ := d.other
  have bk : ¬(frame A c).L k b := fun z => kj ((frame A c).linear kx z jx jb xb)
  have aj : ¬(frame A c).L j a := fun z => kj ((frame A c).linear kx ka jx z xa)
  exact ⟨triangle kx ka jx jb ia ib xa bk, triangle ka kx ia ib jx jb xa.symm bk,
    triangle jb jx ib ia kx ka xb.symm aj⟩

theorem differentRays (mw : ¬(frame A c).L k w)
    (d : (frame A c).Ray k j x w i) (e : (frame A c).Ray k j x w l)
    (ne : i≠l) : (P.w i).dir ≠ (P.w l).dir := by
  obtain ⟨a,ia,ka,_⟩ := d.first
  obtain ⟨b,lb,kb,_⟩ := e.first
  have wa : w≠a := fun h => mw (h.symm ▸ ka)
  have wb : w≠b := fun h => mw (h.symm ▸ kb)
  have bi : ¬(frame A c).L i b :=
    fun m => ne ((frame A c).linear d.through m e.through lb wb)
  exact triangle d.through ia e.through lb ka kb wa bi

theorem grid4 (A : P.Protect) (c : Nat) : (frame A c).fourDirections := by
  intro k j x w i l n kj kx jx mk _ a b d ab ad bd
  obtain ⟨e,ki,ji⟩ := differentThree kj kx jx a
  obtain ⟨_,kl,jl⟩ := differentThree kj kx jx b
  obtain ⟨_,kn,jn⟩ := differentThree kj kx jx d
  exact distinctDirections e ki kl kn ji jl jn (differentRays mk a b ab)
    (differentRays mk a d ad) (differentRays mk b d bd)

#print axioms grid4
end Flex.Grid.Patch
