import OneLCOneLEHalterTrace
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw30Halter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def paddedStart : Z := ⟨0,0,bits false 1000000,bits false 1000000⟩

theorem zeros_get (n k : Nat) : (bits false n).getD k false = false := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem padded_blank : embed paddedStart = blank := by
  unfold embed paddedStart blank
  congr 1
  funext x
  simp only [atCell,zeros_get]
  split <;> rfl

theorem padded_project : project paddedStart = expand initial := by
  simp only [project,paddedStart,expand,initial,decode,List.append_nil]

def ticks : Nat := 148060109899

theorem reached (m : Machine) (hm : compatible table m) :
    ∃ c, run m ticks blank = some c ∧ readSlot c = ((5 : Fin 6),false) := by
  have hp : (zrun table ticks paddedStart).map project = some (expand final) := by
    rw [run_project,padded_project]
    exact compressed
  cases hz : zrun table ticks paddedStart with
  | none => simp [hz] at hp
  | some u =>
    have he : project u = expand final := by simpa [hz] using hp
    refine ⟨embed u, ?_, ?_⟩
    · have h := zrun_sound table m hm ticks paddedStart u hz
      rwa [padded_blank] at h
    · rw [read_embed,← final_slot,← he]
      rfl

theorem rest : ∀ s : Slot, s ≠ ((5 : Fin 6),false) → ∃ mv, table s = some (some mv) := by
  intro s hs
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  all_goals first | (exact False.elim (hs rfl)) | (exact ⟨_,rfl⟩)

theorem halter_exact (m : Machine) (hm : compatible table m)
    (k : Nat) (hk : HaltsAfter m k) : k = ticks := by
  obtain ⟨c,hc,hs⟩ := reached m hm
  cases ht : m (5,false) with
  | none =>
    have hn : HaltsAfter m ticks := by
      constructor
      · simp [hc]
      · rw [run,hc]; simp only [Option.bind_some,rawStep,hs,ht,Option.map_none]
    exact halting_time_unique m k ticks hk hn
  | some mv =>
    have htotal : ∀ s, ∃ v, m s = some v := by
      intro s
      by_cases he : s = ((5 : Fin 6),false)
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨v,hv⟩ := rest s he
        exact ⟨v,hm s _ hv⟩
    have hn : ∀ a, (run m a blank).isSome = true := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih =>
        cases h : run m a blank with
        | none => simp [h] at ih
        | some c =>
          obtain ⟨v,hv⟩ := htotal (readSlot c)
          simp [run,h,rawStep,hv]
    have h := hn (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)

theorem bound (B : Nat) (hB : ticks+6 ≤ B)
    (m : Machine) (hm : compatible table m) : WeightedBound B m := by
  intro k d hk hd
  have he := halter_exact m hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal table (by rfl) m hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 150000000000 m :=
  bound _ (by decide +kernel) m hm

theorem cover : Cover (WeightedBound 150000000000) table := Cover.leaf table safe

#print axioms reached
#print axioms halter_exact
#print axioms safe
#print axioms cover
end BB6.Agent50Raw30Halter
