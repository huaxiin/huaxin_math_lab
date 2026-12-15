module
public import Upper
public import Lower
@[expose] public section
/-! The finite product can be parenthesized arbitrarily. The formula counts
completed *internal* sevens, not all the windows crossing all seams. -/
namespace Contacts
namespace Arena
theorem left_wins {A D : Arena} {s : (A.prod D).S} {r}
    (h : (A.prod D).Wins s r) : A.Wins s.1 r := by
  obtain ⟨P,h,cl⟩ := h
  refine ⟨fun x => ∃ y, P (x,y),⟨s.2,h⟩,?_⟩
  rintro x ⟨y,z⟩
  obtain ⟨⟨g,_⟩,b,k⟩ := cl _ z
  refine ⟨g,Nat.le_trans (Nat.le_add_right _ _) b,fun i => ?_⟩
  obtain ⟨⟨a,c⟩,⟨t,u⟩,⟨a',_⟩,w,v⟩ := k (.inl i)
  refine ⟨a,t,a',?_,u,v⟩
  rcases w with ⟨w,_⟩|⟨_,w⟩
  · exact w
  · change t=a at w; subst t; exact A.pass _
theorem right_wins {A D : Arena} {s : (A.prod D).S} {r}
    (h : (A.prod D).Wins s r) : D.Wins s.2 r := by
  obtain ⟨P,h,cl⟩ := h
  refine ⟨fun y => ∃ x, P (x,y),⟨s.1,h⟩,?_⟩
  rintro y ⟨x,z⟩
  obtain ⟨⟨_,g⟩,b,k⟩ := cl _ z
  refine ⟨g,Nat.le_trans (Nat.le_add_left _ _) b,fun i => ?_⟩
  obtain ⟨⟨a,c⟩,⟨t,u⟩,⟨c',_⟩,w,v⟩ := k (.inr i)
  refine ⟨c,u,c',?_,t,v⟩
  rcases w with ⟨_,w⟩|⟨w,_⟩
  · change u=c at w; subst u; exact D.pass _
  · exact w
end Arena

theorem one_limit {k r} (h : Site.game.Wins (.blank k) r) : k ≤ 17 := by
  obtain ⟨_,_,b⟩ := Arena.wins_closed h
  obtain ⟨x,y,⟨a,p,le,rfl⟩,⟨w,rfl⟩,v⟩ := b (⟨4,by decide⟩ : Fin 32)
  have n := (Arena.necessary Site.pressure v).1
  have ss : Safe (turn (named a) 4 w) := Classical.byContradiction n
  exact Nat.le_trans le (adaptive_limit p ss)

inductive Layout
  | block (k : Nat)
  | join (a b : Layout)
namespace Layout

def game : Layout → Arena
  | .block _ => Site.game
  | .join a b => a.game.prod b.game

def initial : (t : Layout) → t.game.S
  | .block k => Site.blank k
  | .join a b => (a.initial,b.initial)

def permitted : Layout → Prop
  | .block k => k ≤ 17
  | .join a b => a.permitted ∧ b.permitted

def n : Layout → Nat
  | .block _ => 1
  | .join a b => a.n + b.n

def m : Layout → Nat
  | .block k => if k = 17 then 1 else 0
  | .join a b => a.m + b.m

def F (t : Layout) := (t.n + t.m + 1)/2
def keeps (t : Layout) (r : Nat) := t.game.Wins t.initial r

theorem allowed {t : Layout} {r} (h : t.keeps r) : t.permitted := by
  induction t with
  | block k => exact one_limit h
  | join a b ha hb =>
    change (a.game.prod b.game).Wins (a.initial,b.initial) r at h
    exact ⟨ha (Arena.left_wins h),hb (Arena.right_wins h)⟩

theorem sufficient (q : LocalRules) (t : Layout) (ok : t.permitted) :
    ∃ R, Arena.Funding t.game R ∧ R t.initial (t.n+t.m) := by
  induction t with
  | block k =>
    change k ≤ 17 at ok
    refine ⟨Site.R,Site.funding q,?_⟩
    change Site.R (.blank k) (1 + if k = 17 then 1 else 0)
    split
    · exact Site.R.high ok
    · exact Site.R.low (by omega)
  | join a b ha hb =>
    obtain ⟨p,x,i⟩ := ha ok.1
    obtain ⟨v,y,j⟩ := hb ok.2
    exact ⟨_,Arena.funding_prod x y,a.n+a.m,b.n+b.m,i,j,by simp only [n,m]; omega⟩

theorem necessary_meter (t : Layout) (ok : t.permitted) :
    ∃ p : Arena.Meter t.game, Arena.Pressure p ∧ p.val t.initial = t.n+t.m := by
  induction t with
  | block k =>
    change k ≤ 17 at ok
    refine ⟨Site.meter,Site.pressure,?_⟩
    change Site.start k = 1 + if k=17 then 1 else 0
    unfold Site.start; split <;> split <;> omega
  | join a b ha hb =>
    obtain ⟨p,x,i⟩ := ha ok.1
    obtain ⟨v,y,j⟩ := hb ok.2
    refine ⟨_,Arena.pressure_prod x y,?_⟩
    change p.val a.initial + v.val b.initial = a.n+b.n+(a.m+b.m)
    omega

theorem lower_bound {t : Layout} {r} (h : t.keeps r) : t.F ≤ r := by
  obtain ⟨p,v,i⟩ := t.necessary_meter (allowed h)
  have z := (Arena.necessary v h).2
  unfold F
  omega

/-- Exact formula reduced to the finite local input. No assumptions about
the order of visits, fixed partnerships, or a limit on cross-replies. -/
theorem exact_of_rules (q : LocalRules) (t : Layout) (r : Nat) :
    t.keeps r ↔ t.permitted ∧ t.F ≤ r := by
  constructor
  · exact fun h => ⟨allowed h,lower_bound h⟩
  rintro ⟨h,v⟩
  obtain ⟨R,f,p⟩ := sufficient q t h
  unfold F at v
  exact Arena.funded f p (by omega)

#print axioms lower_bound
#print axioms exact_of_rules
end Layout
end Contacts
