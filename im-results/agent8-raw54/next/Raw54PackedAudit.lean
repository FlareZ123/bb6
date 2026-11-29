import Raw54CoarseAudit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.PackedAudit
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6Coverage.Agent50SideCycle
open BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent10ZipAudit
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.OneRDBankAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit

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

theorem pack_zero (xs : List Bool) (h : pack xs = 0) : xs.all (!·) = true := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | true => simp [pack,Bool.toNat] at h
    | false =>
      simp only [pack,Bool.toNat,Nat.zero_add] at h
      simp [ih (by omega)]

theorem pack_eq_padEq (xs ys : List Bool) (h : pack xs = pack ys) : padEq xs ys = true := by
  induction xs generalizing ys with
  | nil => exact pack_zero ys h.symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hx : pack (x::xs) = 0 := h
      have hh : x = false := by
        have H := congrArg (fun v : Nat => v % 2 == 1) hx
        have hzero : (0 % 2 == 1) = false := rfl
        simpa only [pack_head,List.headD_cons,hzero] using H
      have ht : pack xs = 0 := by
        have H := congrArg (fun v : Nat => v / 2) hx
        simpa only [pack_tail,List.tail_cons] using H
      simp only [padEq,hh,Bool.not_false,Bool.true_and]
      exact ih [] ht
    | cons y ys =>
      have hh : x = y := by
        have H := congrArg (fun v : Nat => v % 2 == 1) h
        simpa only [pack_head,List.headD_cons] using H
      have ht : pack xs = pack ys := by
        have H := congrArg (fun v : Nat => v / 2) h
        simpa only [pack_tail,List.tail_cons] using H
      simp [padEq,hh,ih ys ht]

theorem pack_take (xs : List Bool) (n : Nat) : pack (xs.take n) = pack xs % (2^n) := by
  induction n generalizing xs with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    cases xs with
    | nil => simp [pack]
    | cons b t =>
      rw [List.take_succ_cons,pack,ih,pack,Nat.pow_succ]
      have hp : 0 < 2^n := Nat.pow_pos (by decide)
      have hr : pack t % 2^n < 2^n := Nat.mod_lt _ hp
      have hb := Bool.toNat_le b
      have he : b.toNat + 2 * pack t = (b.toNat + 2 * (pack t % 2^n)) + (2^n*2) * (pack t / 2^n) := by
        calc
          b.toNat + 2 * pack t = b.toNat + 2 * (pack t % 2^n + 2^n * (pack t / 2^n)) := by rw [Nat.mod_add_div]
          _ = _ := by simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]; rw [Nat.mul_left_comm 2 (2^n)]
      rw [he,Nat.add_mul_mod_self_left]
      apply Eq.symm
      apply Nat.mod_eq_of_lt
      omega

structure Cfg where
  q : Fin 6
  h : Int
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def encode (z : Z) : Cfg := ⟨z.q,z.h,pack z.l,pack z.r⟩
def move (mv : Move) (z : Cfg) : Cfg :=
  if mv.right then ⟨mv.next,z.h+1,z.r % 2 + 2 * (mv.write.toNat + 2 * (z.l / 2)), z.r / 2⟩
  else ⟨mv.next,z.h-1,z.l / 2,mv.write.toNat + 2 * z.r⟩
def step (p : PartialMachine) (z : Cfg) : Option Cfg := ((p (z.q,z.l % 2 == 1)).bind id).map (fun mv => move mv z)
def run (p : PartialMachine) : Nat → Cfg → Option Cfg
  | 0,z => some z
  | n+1,z => (step p z).bind (run p n)

theorem move_encode (mv : Move) (z : Z) : encode (Agent50Zipper.move mv z) = move mv (encode z) := by
  cases h : mv.right <;> simp [encode,Agent50Zipper.move,move,h,pack,pack_head_nat,pack_tail]

theorem step_encode (p : PartialMachine) (z : Z) : (Agent50Zipper.step p z).map encode = step p (encode z) := by
  unfold Agent50Zipper.step step
  simp only [encode,pack_head]
  cases h : (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => exact congrArg some (move_encode mv z)

theorem run_encode (p : PartialMachine) (n : Nat) (z : Z) :
    (zrun p n z).map encode = run p n (encode z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [zrun,run,← step_encode]
    cases h : Agent50Zipper.step p z with
    | none => rfl
    | some t => exact ih t

def window (p : PartialMachine) (right : Bool) (boundary : Int) : Nat → Cfg → Option Cfg
  | 0,z => some z
  | n+1,z => if side right boundary z.h then (step p z).bind (window p right boundary n) else none

theorem window_encode (p : PartialMachine) (right : Bool) (boundary : Int) (n : Nat) (z : Z) :
    (zipWindow p right boundary n z).map encode = window p right boundary n (encode z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [zipWindow,window]
    change Option.map encode (if side right boundary z.h then _ else _) = if side right boundary z.h then _ else _
    by_cases h : side right boundary z.h
    · simp only [h,ite_true,← step_encode]
      cases hstep : Agent50Zipper.step p z with
      | none => rfl
      | some t => exact ih t
    · simp [h]

def tailEq (right : Bool) (boundary : Int) (c d : Cfg) : Bool :=
  decide (c.q = d.q) && decide (side right 0 (d.h-c.h)) &&
    if right then (c.l % 2^((c.h-boundary).toNat+1) == d.l % 2^((c.h-boundary).toNat+1)) && (c.r == d.r)
    else (c.l == d.l) && (c.r % 2^(boundary-c.h).toNat == d.r % 2^(boundary-c.h).toNat)

theorem tailEq_sound (right : Bool) (boundary : Int) (c d : Z)
    (h : tailEq right boundary (encode c) (encode d) = true) : zipTailEq right boundary c d = true := by
  simp only [tailEq,encode,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [zipTailEq,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨of_decide_eq_true h.1.1,of_decide_eq_true h.1.2⟩,?_⟩
  cases right with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq] at h ⊢
    exact ⟨pack_eq_padEq _ _ h.2.1,pack_eq_padEq _ _ (by simpa only [pack_take] using h.2.2)⟩
  | true =>
    simp only [ite_true,Bool.and_eq_true,beq_iff_eq] at h ⊢
    exact ⟨pack_eq_padEq _ _ (by simpa only [pack_take] using h.2.1),pack_eq_padEq _ _ h.2.2⟩

def start : Cfg := ⟨0,0,0,0⟩
def advance (p : PartialMachine) (t : Nat) (z : Cfg) (n : Nat) : Option Cfg :=
  if t ≤ n then run p (n-t) z else run p n start

theorem advance_encode (p : PartialMachine) (t : Nat) (z : Z) (n : Nat) :
    (Agent48PrefixAudit.advance p t z n).map encode = advance p t (encode z) n := by
  unfold Agent48PrefixAudit.advance advance
  split <;> simp only [run_encode]
  rfl

def query (B : Nat) (p : PartialMachine) (n : Nat) (s : Slot) (z : Cfg) : Bool :=
  decide ((z.q,z.l % 2 == 1) = s) && decide (p s = none) && decide (n+6 ≤ B)

theorem query_encode (B : Nat) (p : PartialMachine) (n : Nat) (s : Slot) (z : Z) :
    query B p n s (encode z) = CoarseAudit.queryFast B p n s z := by
  simp only [query,CoarseAudit.queryFast,encode,pack_head]

def cycleAt (p : PartialMachine) (t : Nat) (z : Cfg) (e k : Nat) (r : Bool) (b : Int) : Bool :=
  match advance p t z e with
  | none => false
  | some c => match window p r b k c with
    | none => false
    | some d => tailEq r b c d

theorem cycleAt_sound (p : PartialMachine) (t : Nat) (z : Z) (e k : Nat) (r : Bool) (b : Int)
    (h : cycleAt p t (encode z) e k r b = true) : Agent48PrefixAudit.cycleAt p t z e k r b = true := by
  rw [cycleAt,← advance_encode] at h
  rw [Agent48PrefixAudit.cycleAt]
  cases hc : Agent48PrefixAudit.advance p t z e with
  | none => simp [hc] at h
  | some c =>
    simp only [hc,Option.map_some,← window_encode] at h
    cases hd : zipWindow p r b k c with
    | none => simp [hd] at h
    | some d =>
      simp only [hd,Option.map_some] at h
      simpa only [hd] using tailEq_sound r b c d h

def checkAt (bank : Array Envelope) (B : Nat) (p : PartialMachine) (t : Nat) (z : Cfg) : BankAudit → Bool
  | .unresolved => true
  | .last n s => match advance p t z n with
    | none => false
    | some c => query B p n s c && restOK p s
  | .cycle e k r b => decide (0 < k) && cycleAt p t z e k r b
  | .far i => match bank[i]? with
    | none => false
    | some env => env.accepts p
  | .split n s kids => match advance p t z n with
    | none => false
    | some c => query B p n s c && allMoves (fun mv => checkAt bank B (refine p s (some mv)) n c (kids mv))
termination_by structural a => a

theorem checkAt_sound (bank : Array Envelope) (B : Nat) (p : PartialMachine) (a : BankAudit) (t : Nat) (z : Z)
    (h : checkAt bank B p t (encode z) a = true) : CoarseAudit.checkAt bank B p t z a = true := by
  induction a generalizing p t z with
  | unresolved => rfl
  | last n s =>
    rw [checkAt,← advance_encode] at h
    rw [CoarseAudit.checkAt]
    cases hc : Agent48PrefixAudit.advance p t z n with
    | none => simp [hc] at h
    | some c => simpa only [hc,Option.map_some,query_encode] using h
  | cycle e k r b =>
    simp only [checkAt,Bool.and_eq_true] at h
    simp only [CoarseAudit.checkAt,Bool.and_eq_true]
    exact ⟨h.1,cycleAt_sound p t z e k r b h.2⟩
  | far i => exact h
  | split n s kids ih =>
    rw [checkAt,← advance_encode] at h
    rw [CoarseAudit.checkAt]
    cases hc : Agent48PrefixAudit.advance p t z n with
    | none => simp [hc] at h
    | some c =>
      simp only [hc,Option.map_some,query_encode,Bool.and_eq_true] at h
      simp only [Bool.and_eq_true]
      refine ⟨h.1,?_⟩
      unfold allMoves
      apply List.all_eq_true.mpr
      intro q hq
      apply List.all_eq_true.mpr
      intro w hw
      apply List.all_eq_true.mpr
      intro r hr
      let mv : Move := ⟨w,r,q⟩
      exact ih mv (refine p s (some mv)) n c (allMoves_sound _ h.2 mv)

def prefixCheck (bank : Array Envelope) (B : Nat) (p : PartialMachine) (a : BankAudit) : Bool :=
  checkAt bank B p 0 start a

theorem prefixCheck_sound {bank : Array Envelope} {B : Nat} {p : PartialMachine} {a : BankAudit}
    (h : prefixCheck bank B p a = true) : CoarseAudit.prefixCheck bank B p a = true :=
  checkAt_sound bank B p a 0 Agent31Pump.start h

theorem close {bank : Array Envelope} {a b : Nat} {p : PartialMachine} {t : BankAudit}
    {ks : List (List (Option Transition))} (hab : a ≤ b)
    (hb : CoarseAudit.verified bank) (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) (hc : prefixCheck bank a p t = true)
    (hkeys : ∀ k ∈ residualKeys p t, k ∈ ks) (hres : CoveredKeys b ks) : Cover (WeightedBound b) p :=
  CoarseAudit.close hab hb hf hno (prefixCheck_sound hc) hkeys hres

#print axioms pack_take
#print axioms tailEq_sound
#print axioms checkAt_sound
#print axioms close
end BB6.Agent8Raw54.PackedAudit
