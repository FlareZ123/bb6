import Raw54OneRDChunk
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.FastStack
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent8Raw54.OneRDChunk BB6.Agent8Raw54.OneRDGraft BB6.Agent50TNFPilot

def pack : List Bool → Nat
  | [] => 0
  | b::t => b.toNat + 2 * pack t

theorem pack_head (xs : List Bool) : (pack xs % 2 == 1) = xs.headD false := by
  cases xs with
  | nil => rfl
  | cons b t => cases b <;> simp [pack, Bool.toNat, Nat.add_mod]

theorem pack_head_nat (xs : List Bool) : pack xs % 2 = (xs.headD false).toNat := by
  cases xs with
  | nil => rfl
  | cons b t => cases b <;> simp [pack, Bool.toNat, Nat.add_mod]

theorem pack_tail (xs : List Bool) : pack xs / 2 = pack xs.tail := by
  cases xs with
  | nil => rfl
  | cons b t => cases b <;> simp [pack, Bool.toNat] <;> omega

structure Cfg where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def encode (z : Z0) : Cfg := ⟨z.q,pack z.l,pack z.r⟩

def move (mv : Move) (z : Cfg) : Cfg :=
  if mv.right then ⟨mv.next,z.r % 2 + 2 * (mv.write.toNat + 2 * (z.l / 2)), z.r / 2⟩
  else ⟨mv.next,z.l / 2,mv.write.toNat + 2 * z.r⟩

def step (p : PartialMachine) (z : Cfg) : Option Cfg :=
  ((p (z.q,z.l % 2 == 1)).bind id).map (fun mv => move mv z)

def run (p : PartialMachine) : Nat → Cfg → Option Cfg
  | 0,z => some z
  | n+1,z => (step p z).bind (run p n)

theorem move_encode (mv : Move) (z : Z0) : encode (move0 mv z) = move mv (encode z) := by
  cases h : mv.right <;> simp [encode,move0,move,h,pack,pack_head_nat,pack_tail]

theorem step_encode (p : PartialMachine) (z : Z0) : (step0 p z).map encode = step p (encode z) := by
  unfold step0 step
  simp only [encode,pack_head]
  cases h : (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => exact congrArg some (move_encode mv z)

theorem run_encode (p : PartialMachine) (n : Nat) (z : Z0) :
    (run0 p n z).map encode = run p n (encode z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [run0,run,← step_encode]
    cases h : step0 p z with
    | none => rfl
    | some t => exact ih t

theorem run_add (p : PartialMachine) (n k : Nat) (z : Cfg) :
    run p (n+k) z = (run p n z).bind (run p k) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [run]
    cases step p z with
    | none => rfl
    | some t => exact ih t

theorem join {p : PartialMachine} {n k : Nat} {a b c : Cfg}
    (h : run p n a = some b) (g : run p k b = some c) :
    run p (n+k) a = some c := by
  rw [run_add,h]; exact g

theorem joinExact {p : PartialMachine} {n k t : Nat} {a b c : Cfg}
    (ht : n+k=t) (h : run p n a = some b) (g : run p k b = some c) :
    run p t a = some c := ht ▸ join h g

def start : Cfg := ⟨0,0,0⟩

theorem fastLast {p : PartialMachine} {n : Nat} {s : Slot} {z : Cfg} {B : Nat}
    (hr : run p n start = some z)
    (hq : (z.q,z.l % 2 == 1) = s)
    (hh : p s = none) (hw : weightOK p s n B = true)
    (rest : restOK p s = true)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) : Cover (WeightedBound B) p := by
  have he : (run0 p n (project Agent31Pump.start)).map encode = some z :=
    (run_encode p n (project Agent31Pump.start)).trans hr
  rw [← run_project p n Agent31Pump.start] at he
  cases hz : zrun p n Agent31Pump.start with
  | none => simp [hz] at he
  | some c =>
    simp only [hz,Option.map_some,Option.some.injEq] at he
    have hs : (c.q,c.l.headD false) = s := by
      rw [← he] at hq
      simpa only [encode,project,pack_head] using hq
    exact chunkLast hz hs hh hw rest hf hno

#print axioms run_encode
#print axioms fastLast
end BB6.Agent8Raw54.FastStack
