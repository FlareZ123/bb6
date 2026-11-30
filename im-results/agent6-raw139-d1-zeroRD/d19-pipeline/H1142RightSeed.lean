import H1142PackedTrace
import H1142RightFAR

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent6H1142

def seedTail : List Bool := ("0010101010101010101010101010101010101010101001010101010101010101010101010110110101011010101101101010101010101011011010101010110100101010010101010101010101010101010101".toList.map (· == '1'))
def rightSeed : RightState := ⟨0,2,[],true::seedTail⟩
def paddedSeed (n : Nat) (h : Int) : Z := ⟨2,h,true::leftShape 0 (List.replicate n false),seedTail⟩

theorem pack_zeros (n : Nat) : pack (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pack,ih,Bool.toNat]

theorem pack_pad (u : List Bool) (n : Nat) : pack (u++List.replicate n false) = pack u := by
  induction u with
  | nil => exact pack_zeros n
  | cons b u ih => simp only [List.cons_append,pack,ih]

theorem paddedSeed_encode (n : Nat) (h : Int) :
    encode (paddedSeed n h) = (⟨2, 21914474135, 62357403163535093841897606054105424018818546881876⟩ : Packed) := by
  change (⟨2, pack ((true::leftShape 0 [])++List.replicate n false),pack seedTail⟩ : Packed) = _
  rw [pack_pad]
  rfl

/-- The padded left stock is physically the same tape as the authentic seed.
    Its head coordinate is taken from the source execution, so the packed
    replay need not preserve or guess absolute position. -/
theorem originalSeed_reached : ∃ z, zrun p 51622 start = some z ∧
    ∀ n, embed (paddedSeed n z.h) = embed z := by
  have hp := (encode_run p 51622 start).trans packed_entry
  cases hz : zrun p 51622 start with
  | none => simp [hz] at hp
  | some z =>
    refine ⟨z,rfl,?_⟩
    intro n
    have he : encode z = (⟨2, 21914474135, 62357403163535093841897606054105424018818546881876⟩ : Packed) := by simpa [hz] using hp
    exact encode_embed rfl ((paddedSeed_encode n z.h).trans he.symm)

/-- It suffices to prove infinite survival of one explicit one-sided
    51-phase machine. This theorem makes no assertion of its survival. -/
theorem never_of_right_survival
    (safe : ∀ n, (rightRun n rightSeed).isSome = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  cases hr : rightRun n rightSeed with
  | none => have h := safe n; simp [hr] at h
  | some t =>
    obtain ⟨v,hstock⟩ := future_prefix (show n≤51*n by omega) (round_stock n 0 [])
    have hs : Script (future n rightSeed.phase) (leftShape 0 (List.replicate (6*n) false)) v := by
      simpa only [rightSeed,List.append_nil] using hstock
    obtain ⟨k,u,hk,hkrun⟩ := rightRun_sound n hr hs
    obtain ⟨z0,hz0,hpad⟩ := originalSeed_reached
    have hz : (zrun p k (paddedSeed (6*n) z0.h)).map project = some (lift u t) :=
      (run_project p k (paddedSeed (6*n) z0.h)).trans hkrun
    cases hzr : zrun p k (paddedSeed (6*n) z0.h) with
    | none => simp [hzr] at hz
    | some z =>
      have h1 := zrun_sound p m hm 51622 start z0 hz0
      have h2 := zrun_sound p m hm k (paddedSeed (6*n) z0.h) z hzr
      rw [start_embed] at h1
      rw [hpad] at h2
      have htotal : run m (51622+k) blank = some (embed z) := by
        rw [run_append,h1]; exact h2
      rw [show 51622+k=n+(51622+k-n) by omega,run_append] at htotal
      cases he : run m n blank with
      | none => simp [he] at htotal
      | some c => rfl

theorem never_of_right_FAR {D : Type} (C : RightFAR D) (hs : C.safe rightSeed)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_right_survival (C.survival rightSeed hs) m hm

#print axioms never_of_right_FAR
#print axioms originalSeed_reached
#print axioms never_of_right_survival
end BB6.Agent6H1142.Interaction
