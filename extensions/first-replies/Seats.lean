import ClearBox
open Relay Relay.Mark
namespace Threats.Test
open Arrow Correlation Octet Density
variable {X : Type} {S : Square → Prop} {o x : Square} {d : Dir} {j i : Int}


def double (A : Nat → Square → Prop) (D : Nat → Dir) (l : Nat) (x : Square) :=
  ∃ k j, k<l ∧ j<l ∧ D k≠D j ∧ A k x ∧ A j x

def num : Dir → Nat
  | .hori => 0
  | .vert => 1
  | .up => 2
  | .down => 3

def tag (z x : Square) (d : Dir) : Square × Nat :=
  (x,if x=z then num d else 0)

theorem other (A : Nat → Square → Prop) (D : Nat → Dir) (l : Nat) (B : List Square)
    (v : B.length+3<2*l) (c : ∀ k, k<l → ∀ x, A k x → x∈B)
    (u : ∀ k, k<l → ∃ x y, x≠y ∧ A k x ∧ A k y)
    (e : ∀ k, k<l → ∀ j, j<l → ∀ x, A k x → A j x → D k=D j → k=j)
    (z : Square) :
    ∃ x ∈ B, x≠z ∧ double A D l x := by
  apply Classical.byContradiction
  intro r
  let K := fun (k : Nat) t => ∃ x, A k x ∧ tag z x (D k)=t
  have test (k : Nat) (h : k∈List.range l) :
      ∃ x y, x≠y ∧ K k x ∧ K k y := by
    obtain ⟨x,y,n,a,b⟩ := u k (List.mem_range.mp h)
    exact ⟨_,_,fun q => n (congrArg Prod.fst q),⟨x,a,rfl⟩,y,b,rfl⟩
  have unique (k : Nat) (m : k∈List.range l) (j : Nat) (n : j∈List.range l)
      (t : k≠j) (i) (p : K k i) (q : K j i) : False := by
    obtain ⟨x,a,rfl⟩ := p
    obtain ⟨y,b,s⟩ := q
    have : y=x := congrArg Prod.fst s
    subst y
    have g := List.mem_range.mp m
    have h := List.mem_range.mp n
    have f : D k≠D j := fun w => t (e k g j h x a b w)
    by_cases d : x=z
    · subst x
      have q : num (D j)=num (D k) := by simpa [tag] using s
      apply f
      generalize D k=dk at q ⊢
      generalize D j=dj at q ⊢
      cases dk <;> cases dj <;> simp [num] at q ⊢
    exact r ⟨x,c k g x a,d,k,j,g,h,f,a,b⟩
  obtain ⟨s,d,w,m⟩ := allocation K _ List.nodup_range test unique
  let R := (B.map (fun x => (x,(0:Nat))))++[(z,1),(z,2),(z,3)]
  have sub : s ⊆ R := by
    intro i h
    obtain ⟨k,j,x,a,rfl⟩ := m _ h
    have b := c k (List.mem_range.mp j) x a
    by_cases eq : x=z
    · subst x
      cases q : D k <;> simp [R,tag,num,b]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x,b,by simp [tag,eq]⟩)
  have := d.length_le_of_subset sub
  simp only [List.length_range] at w
  simp only [R,List.length_append,List.length_map,List.length_cons,List.length_nil] at this
  omega

theorem twoBends (A : Nat → Square → Prop) (D : Nat → Dir) (l : Nat) (B : List Square)
    (v : B.length+3<2*l) (c : ∀ k, k<l → ∀ x, A k x → x∈B)
    (u : ∀ k, k<l → ∃ x y, x≠y ∧ A k x ∧ A k y)
    (e : ∀ k, k<l → ∀ j, j<l → ∀ x, A k x → A j x → D k=D j → k=j) :
    ∃ x y, x∈B ∧ y∈B ∧ x≠y ∧ double A D l x ∧ double A D l y := by
  obtain ⟨y,g,_,w⟩ := other A D l B v c u e (0,0)
  obtain ⟨x,h,f,z⟩ := other A D l B v c u e y
  exact ⟨x,y,h,g,f,z,w⟩

#print axioms twoBends
end Threats.Test

