import Reflections
open Relay Relay.Mark
namespace StripBook.Higher.Jagged

/-- The tooth is cell 0, all full rows start at 1. -/
def bump (g : List Nat) := g.map Nat.succ
def shortGoals : Family :=
  [[0,2,6], [0,3,8], [2,5], [3,6,9], [2,7,12],
   [1,5,9], [3,7,11,15,19], [4,8,12,16]]

def cap (n : Nat) := (tile n).map bump ++ shortGoals
def J (n : Nat) := Wins (cap n)

inductive Zone where
  | bot | top | ends
  deriving DecidableEq
open Zone

def center (x : Nat) : Zone × Nat :=
  if x = 1 then (bot,0) else if x = 2 then (top,0) else (ends,x)

def spot (m i : Nat) : Zone × Nat :=
  if i < 4*m then (bot, Nat.succ (revRow m i))
  else if i < 4*(m+1) then center (i-4*m)
  else (top,Nat.succ (lr (i-4*(m+1))))

set_option maxHeartbeats 1200000 in
theorem injection (m i j : Nat) (h : spot m i = spot m j) : i = j := by
  unfold spot center at h
  repeat' split at h
  all_goals simp [revRow,lr] at h
  all_goals omega

theorem insideOffset {m : Nat} (hm : 6 ≤ m) (i : Nat) :
    spot m (i + 4*(m-6)) = spot 6 i := by
  unfold spot
  by_cases e : i < 4*6
  · rw [ite_eq_left (by omega : i+4*(m-6)<4*m),ite_eq_left e]
    have eq : revRow m (i+4*(m-6)) = revRow 6 i := by unfold revRow; omega
    rw [eq]
  rw [ite_eq_right (by omega : ¬i+4*(m-6)<4*m),ite_eq_right e]
  by_cases f : i < 4*(6+1)
  · rw [ite_eq_left (by omega : i+4*(m-6)<4*(m+1)),ite_eq_left f]
    congr 1
    omega
  rw [ite_eq_right (by omega : ¬i+4*(m-6)<4*(m+1)),ite_eq_right f]
  rw [show i+4*(m-6)-4*(m+1)=i-4*(6+1) by omega]

def game (m n : Nat) : Zone → Family
  | bot => cap m
  | top => cap n
  | ends => [[0,3]]

def danger (m n : Nat) := spread (fun k => bad (game m n k))
def catches (m n : Nat) (g : List Nat) :=
  [bot,top,ends].any fun k => (game m n k).any fun f =>
    f.all fun i => (g.map (spot m)).contains (k,i)

set_option maxHeartbeats 3000000
theorem windowCheck : (tile 13).all (catches 6 6) = true := by decide +kernel

theorem subCap {m n : Nat} (le : m ≤ n) {g : List Nat} (h : g ∈ cap m) : g ∈ cap n := by
  rcases List.mem_append.mp h with r|r
  · obtain ⟨l,k,rfl⟩ := List.mem_map.mp r
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l,subTile le k,rfl⟩))
  exact List.mem_append.mpr (.inr r)

theorem near {m n : Nat} (hm : 6 ≤ m) (hn : 6 ≤ n) {p : Board (Zone × Nat)}
    (z : bad (tile 13) (fun i => p (spot m (i+4*(m-6))))) : danger m n p := by
  obtain ⟨g,h,b⟩ := z
  obtain ⟨k,_,s⟩ := List.any_eq_true.mp (List.all_eq_true.mp windowCheck g h)
  obtain ⟨f,r,t⟩ := List.any_eq_true.mp s
  refine ⟨k,f,?_,?_⟩
  · cases k with
    | bot => exact subCap hm r
    | top => exact subCap hn r
    | ends => exact r
  intro i hi
  have mem : (k,i) ∈ g.map (spot 6) := by simpa using List.all_eq_true.mp t i hi
  obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
  have this : p (spot m (j + 4*(m-6))) = black := b j hj
  rw [insideOffset hm,e] at this
  exact this

def translated (p : Board Nat) (r : Nat) : Board Nat := fun i => p (i+4*r)

theorem splitWindow {m n : Nat} (hm : 6 ≤ m) (p : Board Nat)
    (h : bad (tile (m+1+n)) p) :
    bad (tile m) p ∨ bad (tile n) (translated p (m+1)) ∨
    bad (tile 13) (translated p (m-6)) := by
  obtain ⟨g,mem,r⟩ := h
  have part (y k : Nat) (f : Nat → List Nat)
      (hk : 1 ≤ k ∧ k ≤ 7) (fin : y+k ≤ m+1+n)
      (orig : f y = g)
      (valid : ∀ h z : Nat, z+k ≤ h → f z ∈ tile h)
      (move : ∀ a b i : Nat, i ∈ f a → i+4*b ∈ f (a+b)) :
      bad (tile m) p ∨ bad (tile n) (translated p (m+1)) ∨
      bad (tile 13) (translated p (m-6)) := by
    by_cases e : y+k ≤ m
    · exact .inl ⟨g,orig ▸ valid m y e,r⟩
    by_cases u : m+1 ≤ y
    · right; left
      refine ⟨f (y-(m+1)),valid _ _ (by omega),?_⟩
      intro i hi
      have w := move (y-(m+1)) (m+1) i hi
      rw [Nat.sub_add_cancel u,orig] at w
      exact r _ w
    right; right
    refine ⟨f (y-(m-6)),valid _ _ (by omega),?_⟩
    intro i hi
    have w := move (y-(m-6)) (m-6) i hi
    rw [Nat.sub_add_cancel (by omega : m-6 ≤ y),orig] at w
    exact r _ w
  simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at mem
  rcases mem with ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩
  · refine part y 1 (fun z => (List.range 4).map fun x => x+4*z) (by decide) (by omega) rfl ?_ ?_
    · intro h z hz
      simp only [tile,List.mem_append,List.mem_map,List.mem_range]
      exact .inl (.inl (.inl ⟨z,by omega,rfl⟩))
    intro a b i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨x,hx,by omega⟩
  · refine part y 4 (fun z => (List.range 4).map fun x => x+4*(z+x)) (by decide) (by omega) rfl ?_ ?_
    · intro h z hz
      simp only [tile,List.mem_append,List.mem_map,List.mem_range]
      exact .inl (.inl (.inr ⟨z,by omega,rfl⟩))
    intro a b i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨x,hx,by omega⟩
  · refine part y 4 (fun z => (List.range 4).map fun x => x+4*(z+3-x)) (by decide) (by omega) rfl ?_ ?_
    · intro h z hz
      simp only [tile,List.mem_append,List.mem_map,List.mem_range]
      exact .inl (.inr ⟨z,by omega,rfl⟩)
    intro a b i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hx
    exact List.mem_map.mpr ⟨x,hx,by omega⟩
  · refine part y 7 (fun z => (List.range 7).map fun i => x+4*(z+i)) (by decide) (by omega) rfl ?_ ?_
    · intro h z hz
      simp only [tile,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
      exact .inr ⟨x,hx,z,by omega,rfl⟩
    intro a b i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨x,hx,by omega⟩

theorem tileBound {m i : Nat} {g : List Nat} (h : g ∈ tile m) (k : i ∈ g) : i < 4*m := by
  simp only [tile,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap] at h
  rcases h with ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩ <;>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp k <;> have := List.mem_range.mp hz <;> omega

theorem bumpBad {k : Nat} {p : Board Nat} (h : bad (tile k) (fun i => p (i+1))) :
    bad (cap k) p := by
  obtain ⟨g,mem,r⟩ := h
  refine ⟨bump g,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,mem,rfl⟩)),?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact r _ hj

theorem covering {m n : Nat} (hm : 6 ≤ m) (hn : 6 ≤ n) (p : Board (Zone × Nat))
    (z : bad (tile (m+1+n)) (p ∘ spot m)) : danger m n p := by
  rcases splitWindow hm _ z with e|e|e
  · refine ⟨bot, bumpBad (p:=fun i => p (bot,i)) (flipVertical (n:=m) ?_)⟩
    obtain ⟨g,h,k⟩ := e
    refine ⟨g,h,?_⟩
    intro i hi
    have a := tileBound h hi
    simpa only [Function.comp_apply,spot,rev,ite_eq_left a] using k i hi
  · refine ⟨top, bumpBad (p:=fun i => p (top,i)) (flipHorizontal (n:=n) ?_)⟩
    obtain ⟨g,h,k⟩ := e
    refine ⟨g,h,?_⟩
    intro i hi
    have a : ¬i+4*(m+1)<4*m := by omega
    have b : ¬i+4*(m+1)<4*(m+1) := by omega
    simpa only [Function.comp_apply,spot,translated,ite_eq_right a,ite_eq_right b,Nat.add_sub_cancel] using k i hi
  exact near hm hn e

theorem noGoals : Wins [] := by
  apply firstMove <;> simp
theorem pairWin : Wins [[0,3]] := by
  apply firstMove
  · simp
  intro x hx
  simp at hx
  rcases hx with rfl|rfl
  · exact ⟨3,by decide,noGoals⟩
  exact ⟨0,by decide,noGoals⟩

theorem glued {m n : Nat} (hm : 6 ≤ m) (hn : 6 ≤ n) (x : J m) (y : J n) :
    Wins (tile (m+1+n)) := by
  have h : Defends (danger m n) := by
    apply simultaneous
    intro k
    cases k with
    | bot => exact x
    | top => exact y
    | ends => exact pairWin
  exact restrict (spot m) (injection m) (covering hm hn) h

theorem singleRow {m n h : Nat} (hm : 6 ≤ m) (hn : 6 ≤ n) (x : J m) (y : J n)
    (le : h ≤ m+1+n) : RealDefense h :=
  finish (down le (glued hm hn x y))

theorem twentyNine (x : J 14) : RealDefense 29 :=
  singleRow (m:=14) (n:=14) (by decide) (by decide) x x (by decide)

#print axioms singleRow
#print axioms twentyNine
end StripBook.Higher.Jagged

