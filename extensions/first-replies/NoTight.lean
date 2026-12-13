import Oblique
open Relay Relay.Mark
namespace Threats.Density
open Arrow Correlation Octet
variable {I : Board Square → Prop} {M : Square → Prop} {p : Table}
variable {o : Square} {r : Bool} {d : Dir}

theorem forkBarrier (u : Closed (loss lines) I) (v : committed I M p true)
    (j : oneToOne p M) (k : four p M (front o r) 1)
    (a : thin p M (wing o r .hori)) (b : thin p M (wing o r .vert)) : False := by
  obtain ⟨_,f⟩ := selectFour u v j a
  obtain ⟨_,g⟩ := selectFour u v j b
  obtain ⟨i,l,_,x,y⟩ := forcedTip u v j (.inl rfl) f k
  obtain ⟨z,t,_,q,w⟩ := forcedTip u v j (.inr rfl) g k
  apply j _ x _ q _ (y.trans w.symm)
  cases r <;> simp only [wing,pos,walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false,ne_eq,Prod.ext_iff] <;> omega

theorem noTight (u : Closed (loss lines) I) (v : committed I M p true)
    (j : oneToOne p M) (o : Square) : ¬tight p M o := by
  intro h
  obtain ⟨r,w⟩ := adjacent u v (fun _ => j) h .up
  have f : four p M (front o r) 1 := by
    refine ⟨by decide,by decide,?_⟩
    intro i k b
    exact k.2.2 (h.2 .up r i 1 k.1 k.2.1 (by decide) (by decide) b w)
  exact forkBarrier u v j f (h.2 _ _) (h.2 _ _)

#print axioms forkBarrier
#print axioms noTight
end Threats.Density

