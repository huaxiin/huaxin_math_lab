import Forced
import StarPlay
open Relay Relay.Mark
namespace Threats.Star
open Force Site

def headTask (t : Square) : Force.Task Square :=
  ⟨locate t b,locate t g,[b,g].map (locate t)⟩
def rightTask (t : Square) : Force.Task Square :=
  ⟨locate t a,locate t c,[a,b,c].map (locate t)⟩
def midX (t : Square) : Force.Task Square :=
  ⟨locate t c,locate t a,[a,b,c].map (locate t)⟩
def highTask (t : Square) : Force.Task Square :=
  ⟨locate t d,locate t f,[b,d,f].map (locate t)⟩
def midY (t : Square) : Force.Task Square :=
  ⟨locate t f,locate t d,[b,d,f].map (locate t)⟩

def stages : List (Force.Task Square) :=
  [headTask (0,-1),midX (0,-1),headTask (0,0),rightTask (0,0),
   headTask (1,0),highTask (1,0),headTask (1,1),midY (1,1),
   headTask (1,2),headTask (1,-2),highTask (1,-2),headTask (-1,1),
   midX (-1,1),midY (-1,1),headTask (-2,2),rightTask (-2,2)]
def aims : Fork Square :=
  ⟨(1,-1),(3,1),(-1,1),run (0,-2) .up 7,run (-4,4) .down 7⟩
def packet := needed aims stages
def small (g : List Square) :=
  ∃ t, g = [Site.b,Site.g].map (locate t) ∨ g = [a,b,c].map (locate t) ∨
    g = [b,d,f].map (locate t)

theorem stays : ∀ t ∈ stages, small t.g := by
  intro t h0
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at h0
  rcases h0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨_,.inl rfl⟩ | exact ⟨_,.inr (.inl rfl)⟩ | exact ⟨_,.inr (.inr rfl)⟩

set_option maxHeartbeats 900000 in
theorem verified : clean (fun _ => free) aims stages := by decide +kernel

theorem noPacket : ¬ Defends (loss (fun v => v ∈ packet)) :=
  impossible aims stages verified

theorem trap {L : List Square → Prop} (s : ∀ v, small v → L v)
    (u : L (run (0,-2) .up 7)) (d : L (run (-4,4) .down 7)) :
    ¬ Defends (loss L) := by
  rintro ⟨I,h⟩
  refine attack h aims stages ?_ h.empty verified
  intro v t
  rcases List.mem_append.mp t with m|m
  · obtain ⟨i,k,rfl⟩ := List.mem_map.mp m
    exact s _ (stays _ k)
  rcases List.mem_cons.mp m with rfl|m
  · exact u
  obtain rfl := List.mem_singleton.mp m
  exact d

#print axioms trap
end Threats.Star

