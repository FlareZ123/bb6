import SweepPumping
import D1Late
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D19ListCycle
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def start : Z := ⟨0,0,[],[]⟩
theorem start_embed : Agent50Zipper.embed start = blank := by
  unfold Agent50Zipper.embed start blank
  congr 1
  funext x
  simp [Agent50Zipper.atCell]

theorem never_of_cycle (p : PartialMachine) (e k : Nat) (q : Fin 6) (a : Bool)
    (L0 R W : List Bool) (hk : 0 < k)
    (entry : run0 p e (project start) = some ⟨q,a::L0,R⟩)
    (period : ∀ L : List Bool, run0 p k ⟨q,a::L,R⟩ = some ⟨q,a::(W++L),R⟩)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have reach : ∀ n : Nat, ∃ L : List Bool, run0 p (e+n*k) (project start) = some ⟨q,a::L,R⟩ := by
    intro n
    induction n with
    | zero => exact ⟨L0,by simpa using entry⟩
    | succ n ih =>
      obtain ⟨L,hL⟩ := ih
      refine ⟨W++L,?_⟩
      have hh := join0 hL (period L)
      simpa only [Nat.succ_mul,Nat.add_assoc] using hh
  intro n
  obtain ⟨L,hL⟩ := reach n
  let t := e+n*k
  have hnt : n ≤ t := by
    have hp : n*1 ≤ n*k := Nat.mul_le_mul_left n (by omega)
    simp only [Nat.mul_one] at hp
    dsimp [t]
    omega
  have hz : (zrun p t start).map project = some ⟨q,a::L,R⟩ :=
    (run_project p t start).trans hL
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some u =>
    have H := zrun_sound p m hm t start u h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (Agent50Zipper.embed u) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem cover_of_cycle (p : PartialMachine) (B e k : Nat) (q : Fin 6) (a : Bool)
    (L0 R W : List Bool) (hk : 0 < k)
    (entry : run0 p e (project start) = some ⟨q,a::L0,R⟩)
    (period : ∀ L : List Bool, run0 p k ⟨q,a::L,R⟩ = some ⟨q,a::(W++L),R⟩) :
    Cover (WeightedBound B) p :=
  .leaf p (fun m hm => weighted_never B m (never_of_cycle p e k q a L0 R W hk entry period m hm))
#print axioms cover_of_cycle
end BB6.Agent6D19ListCycle
