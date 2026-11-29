import Raw132LDRunCert
import SweepPumping
import FARCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDRunBridge
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent2Raw132LDRunKernel BB6.Agent2Raw132LDRunCert

/-- false is literal 10147, true is literal 14341. -/
def table (v : Bool) : PartialMachine :=
  if v then FAR.fromCodes [7,0,11,24,13,1,17,11,14,22,22,0]
  else FAR.fromCodes [7,0,11,24,13,1,17,20,14,18,5,0]

def bits : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2 * bits bs

theorem bits_head (l : List Bool) : (bits l) % 2 = (l.headD false).toNat := by
  cases l with
  | nil => rfl
  | cons b t => cases b <;> simp [bits, Bool.toNat] <;> omega

theorem bits_tail (l : List Bool) : (bits l) / 2 = bits l.tail := by
  cases l with
  | nil => rfl
  | cons b t => cases b <;> simp [bits, Bool.toNat] <;> omega

theorem bits_head_eq {l r : List Bool} (h : bits l = bits r) :
    l.headD false = r.headD false := by
  have hh := congrArg (fun n => n % 2) h
  rw [bits_head, bits_head] at hh
  cases hl : l.headD false <;> cases hr : r.headD false <;> simp_all [Bool.toNat]

theorem bits_tail_eq {l r : List Bool} (h : bits l = bits r) : bits l.tail = bits r.tail := by
  rw [← bits_tail, ← bits_tail, h]

/-- Infinite zero tails are identified; no finite-tape boundary hypothesis. -/
def Equiv (z w : Z0) : Prop := z.q = w.q ∧ bits z.l = bits w.l ∧ bits z.r = bits w.r

theorem equiv_refl (z : Z0) : Equiv z z := ⟨rfl,rfl,rfl⟩
theorem equiv_symm {z w : Z0} (h : Equiv z w) : Equiv w z := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
theorem equiv_trans {a b c : Z0} (h : Equiv a b) (g : Equiv b c) : Equiv a c :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

theorem equiv_move (mv : Move) {z w : Z0} (h : Equiv z w) :
    Equiv (move0 mv z) (move0 mv w) := by
  obtain ⟨hq,hl,hr⟩ := h
  have hlt := bits_tail_eq hl
  have hrt := bits_tail_eq hr
  have hrh := bits_head_eq hr
  cases hd : mv.right <;> simp only [Equiv, move0, hd, Bool.false_eq_true, ite_false, ite_true, bits, hlt, hrt, hrh, hr, and_self] <;> rfl

theorem equiv_step (p : PartialMachine) {z w z' : Z0} (h : Equiv z w)
    (hs : step0 p z = some z') : ∃ w', step0 p w = some w' ∧ Equiv z' w' := by
  have hq := h.1
  have hl := bits_head_eq h.2.1
  unfold step0 at hs ⊢
  rw [← hq, ← hl]
  cases hm : (p (z.q,z.l.headD false)).bind id with
  | none => rw [hm] at hs; contradiction
  | some mv =>
    rw [hm] at hs
    change some (move0 mv z) = some z' at hs
    simp only [Option.some.injEq] at hs
    subst z'
    exact ⟨move0 mv w,rfl,equiv_move mv h⟩

theorem equiv_run (p : PartialMachine) (n : Nat) {z w z' : Z0} (h : Equiv z w)
    (hs : run0 p n z = some z') : ∃ w', run0 p n w = some w' ∧ Equiv z' w' := by
  induction n generalizing z w with
  | zero =>
    simp only [run0, Option.some.injEq] at hs
    subst z'
    exact ⟨w,rfl,h⟩
  | succ n ih =>
    cases he : step0 p z with
    | none => simp [run0,he] at hs
    | some z1 =>
      obtain ⟨w1,hw1,heq⟩ := equiv_step p h he
      have hz1 : run0 p n z1 = some z' := by simpa [run0,he] using hs
      obtain ⟨w',hw',heq'⟩ := ih heq hz1
      exact ⟨w', by simpa [run0,hw1] using hw', heq'⟩

def leftWord : List Nat → List Bool
  | [] => []
  | k::ks => List.replicate k true ++ false :: leftWord ks

def rightWord : List Block → List Bool
  | [] => []
  | (r,s)::rs => List.replicate r false ++ List.replicate s true ++ rightWord rs

def cfg (s : Stacks) : Z0 := ⟨0, false :: leftWord s.1, (rightWord s.2).tail⟩

/-- Each local lemma is a finite literal transition computation with arbitrary
    untouched tails. No simulated endpoint is assumed by the final theorem. -/
def Realizes (v : Bool) (l : List Nat) (r : List Block) : Prop :=
  ∀ p, macroPlan l r = some p → ∃ n z, 0 < n ∧
    run0 (table v) n (cfg (l,r)) = some z ∧ Equiv z (cfg (execute p l r))

theorem local000 (v : Bool) : Realizes v [] [] := by
  intro p hp
  change some (⟨[],[(3,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local001 (v : Bool) : Realizes v [] [(3,3)] := by
  intro p hp
  change some (⟨[1,2],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local002 (v : Bool) (rt : List Block) : Realizes v [] ((3,6)::(5,3)::rt) := by
  intro p hp
  change some (⟨[1,2],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local003 (v : Bool) (rt : List Block) : Realizes v [] ((3,6)::(5,9)::rt) := by
  intro p hp
  change some (⟨[1,2],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local004 (v : Bool) (rt : List Block) : Realizes v [] ((3,6)::(7,5)::rt) := by
  intro p hp
  change some (⟨[1,2],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local005 (v : Bool) : Realizes v [] [(3,8)] := by
  intro p hp
  change some (⟨[1,2],[(2,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local006 (v : Bool) (rt : List Block) : Realizes v [] ((5,3)::(5,3)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local007 (v : Bool) (rt : List Block) : Realizes v [] ((5,3)::(5,9)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local008 (v : Bool) (rt : List Block) : Realizes v [] ((5,3)::(7,5)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local009 (v : Bool) : Realizes v [] [(5,5)] := by
  intro p hp
  change some (⟨[],[(3,8)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local010 (v : Bool) (lt : List Nat) : Realizes v (0::lt) [] := by
  intro p hp
  change some (⟨[],[(3,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local011 (v : Bool) (lt : List Nat) : Realizes v (0::lt) [(3,5)] := by
  intro p hp
  change some (⟨[1,2],[(2,2)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local012 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,3)::(5,3)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local013 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,3)::(5,5)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local014 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,3)::(5,6)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local015 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,3)::(5,9)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local016 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,3)::(7,5)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local017 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,3)::(11,5)::rt) := by
  intro p hp
  change some (⟨[],[(3,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local018 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,5)::(3,5)::rt) := by
  intro p hp
  change some (⟨[],[(3,8)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local019 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (0::lt) ((5,6)::(1,3)::rt) := by
  intro p hp
  change some (⟨[],[(3,9)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local020 (v : Bool) (lt : List Nat) : Realizes v (0::lt) [(5,9)] := by
  intro p hp
  change some (⟨[],[(3,12)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local021 (v : Bool) (lt : List Nat) : Realizes v (0::lt) [(7,5)] := by
  intro p hp
  change some (⟨[],[(3,3),(2,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local022 (v : Bool) (lt : List Nat) : Realizes v (0::lt) [(11,5)] := by
  intro p hp
  change some (⟨[],[(3,3),(6,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local023 (v : Bool) (lt : List Nat) : Realizes v (1::lt) [] := by
  intro p hp
  change some (⟨[],[(4,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨14, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨12, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local024 (v : Bool) (lt : List Nat) : Realizes v (1::lt) [(2,2)] := by
  intro p hp
  change some (⟨[3],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local025 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,3)::(5,3)::rt) := by
  intro p hp
  change some (⟨[3],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local026 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,3)::(5,5)::rt) := by
  intro p hp
  change some (⟨[3],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local027 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,3)::(5,6)::rt) := by
  intro p hp
  change some (⟨[3],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local028 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,3)::(5,9)::rt) := by
  intro p hp
  change some (⟨[3],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local029 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,3)::(7,5)::rt) := by
  intro p hp
  change some (⟨[3],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local030 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,3)::(11,5)::rt) := by
  intro p hp
  change some (⟨[3],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local031 (v : Bool) (lt : List Nat) : Realizes v (1::lt) [(2,5)] := by
  intro p hp
  change some (⟨[3],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local032 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,5)::(3,5)::rt) := by
  intro p hp
  change some (⟨[3],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local033 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (1::lt) ((2,6)::(1,3)::rt) := by
  intro p hp
  change some (⟨[3],[(2,4)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local034 (v : Bool) (lt : List Nat) : Realizes v (1::lt) [(2,9)] := by
  intro p hp
  change some (⟨[3],[(2,7)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local035 (v : Bool) (lt : List Nat) : Realizes v (1::lt) [(4,5)] := by
  intro p hp
  change some (⟨[],[(4,7)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨12, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨10, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local036 (v : Bool) (lt : List Nat) : Realizes v (1::lt) [(8,5)] := by
  intro p hp
  change some (⟨[],[(4,3),(3,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨14, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨12, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local037 (v : Bool) (lt : List Nat) : Realizes v (2::lt) [(4,3)] := by
  intro p hp
  change some (⟨[],[(5,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨11, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local038 (v : Bool) (lt : List Nat) : Realizes v (2::lt) [(6,3)] := by
  intro p hp
  change some (⟨[],[(5,3),(1,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local039 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (2::lt) ((10,3)::(5,3)::rt) := by
  intro p hp
  change some (⟨[],[(5,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local040 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (2::lt) ((10,3)::(5,5)::rt) := by
  intro p hp
  change some (⟨[],[(5,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local041 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (2::lt) ((10,3)::(5,9)::rt) := by
  intro p hp
  change some (⟨[],[(5,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local042 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (2::lt) ((10,3)::(11,5)::rt) := by
  intro p hp
  change some (⟨[],[(5,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local043 (v : Bool) (lt : List Nat) : Realizes v (2::lt) [(10,9)] := by
  intro p hp
  change some (⟨[],[(5,3),(5,9)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local044 (v : Bool) (lt : List Nat) : Realizes v (2::lt) [(12,5)] := by
  intro p hp
  change some (⟨[],[(5,3),(7,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨15, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨13, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local045 (v : Bool) (lt : List Nat) : Realizes v (3::lt) [] := by
  intro p hp
  change some (⟨[],[(6,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨16, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨14, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local046 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,1)::(5,3)::rt) := by
  intro p hp
  change some (⟨[0,5],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local047 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,1)::(5,5)::rt) := by
  intro p hp
  change some (⟨[0,5],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local048 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,1)::(5,6)::rt) := by
  intro p hp
  change some (⟨[0,5],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local049 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,1)::(5,9)::rt) := by
  intro p hp
  change some (⟨[0,5],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local050 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,1)::(7,5)::rt) := by
  intro p hp
  change some (⟨[0,5],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local051 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,1)::(11,5)::rt) := by
  intro p hp
  change some (⟨[0,5],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local052 (v : Bool) (lt : List Nat) : Realizes v (3::lt) [(2,3)] := by
  intro p hp
  change some (⟨[5],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local053 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,3)::(3,5)::rt) := by
  intro p hp
  change some (⟨[5],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local054 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (3::lt) ((2,4)::(1,3)::rt) := by
  intro p hp
  change some (⟨[5],[(2,2)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local055 (v : Bool) (lt : List Nat) : Realizes v (3::lt) [(2,7)] := by
  intro p hp
  change some (⟨[5],[(2,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local056 (v : Bool) (lt : List Nat) : Realizes v (5::lt) [(2,1)] := by
  intro p hp
  change some (⟨[0,7],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local057 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((2,1)::(3,5)::rt) := by
  intro p hp
  change some (⟨[0,7],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local058 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((2,2)::(1,3)::rt) := by
  intro p hp
  change some (⟨[7],[(3,3)],true⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local059 (v : Bool) (lt : List Nat) : Realizes v (5::lt) [(2,5)] := by
  intro p hp
  change some (⟨[7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local060 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,3)::(2,5)::rt) := by
  intro p hp
  change some (⟨[1,7],[(4,5)],true⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local061 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,3)::(6,5)::rt) := by
  intro p hp
  change some (⟨[1,7],[(8,5)],true⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local062 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,6)::(5,3)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local063 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,6)::(5,5)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local064 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,6)::(5,6)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local065 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,6)::(5,9)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local066 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,6)::(7,5)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local067 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,6)::(11,5)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local068 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,8)::(3,5)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local069 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (5::lt) ((3,9)::(1,3)::rt) := by
  intro p hp
  change some (⟨[1,7],[(2,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local070 (v : Bool) (lt : List Nat) : Realizes v (5::lt) [(3,12)] := by
  intro p hp
  change some (⟨[1,7],[(2,9)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local071 (v : Bool) (lt : List Nat) : Realizes v (7::lt) [(2,3)] := by
  intro p hp
  change some (⟨[9],[(2,1)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨4, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local072 (v : Bool) (lt : List Nat) : Realizes v (7::lt) [(3,3)] := by
  intro p hp
  change some (⟨[1,9],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local073 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((4,3)::(3,5)::rt) := by
  intro p hp
  change some (⟨[],[(10,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨16, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local074 (v : Bool) (lt : List Nat) : Realizes v (7::lt) [(4,7)] := by
  intro p hp
  change some (⟨[],[(10,9)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨16, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local075 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((5,3)::(1,3)::rt) := by
  intro p hp
  change some (⟨[],[(10,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local076 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,3)::(5,3)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local077 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,3)::(5,5)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local078 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,3)::(5,6)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local079 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,3)::(5,9)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local080 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,3)::(7,5)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local081 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,3)::(11,5)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,3)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local082 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,5)::(3,5)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local083 (v : Bool) (lt : List Nat) (rt : List Block) : Realizes v (7::lt) ((10,6)::(1,3)::rt) := by
  intro p hp
  change some (⟨[],[(10,3),(5,6)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local084 (v : Bool) (lt : List Nat) : Realizes v (7::lt) [(10,9)] := by
  intro p hp
  change some (⟨[],[(10,3),(5,9)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local085 (v : Bool) (lt : List Nat) : Realizes v (7::lt) [(12,5)] := by
  intro p hp
  change some (⟨[],[(10,3),(7,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local086 (v : Bool) (lt : List Nat) : Realizes v (7::lt) [(16,5)] := by
  intro p hp
  change some (⟨[],[(10,3),(11,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local087 (v : Bool) (lt : List Nat) : Realizes v (9::lt) [(2,1)] := by
  intro p hp
  change some (⟨[0,11],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨3, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local088 (v : Bool) (lt : List Nat) : Realizes v (9::lt) [(4,3)] := by
  intro p hp
  change some (⟨[],[(12,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨20, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨18, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local089 (v : Bool) (lt : List Nat) : Realizes v (11::lt) [(3,3)] := by
  intro p hp
  change some (⟨[1,13],[],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨8, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨6, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local090 (v : Bool) (lt : List Nat) : Realizes v (13::lt) [(4,3)] := by
  intro p hp
  change some (⟨[],[(16,5)],false⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  cases v
  · exact ⟨24, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨22, _, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

def context (l : List Nat) (r : List Block) : Stacks := (l.take 1,r.take 2)

def contexts : List Stacks := [
  ([],[]),
  ([],[(3,3)]),
  ([],[(3,6),(5,3)]),
  ([],[(3,6),(5,9)]),
  ([],[(3,6),(7,5)]),
  ([],[(3,8)]),
  ([],[(5,3),(5,3)]),
  ([],[(5,3),(5,9)]),
  ([],[(5,3),(7,5)]),
  ([],[(5,5)]),
  ([0],[]),
  ([0],[(3,5)]),
  ([0],[(5,3),(5,3)]),
  ([0],[(5,3),(5,5)]),
  ([0],[(5,3),(5,6)]),
  ([0],[(5,3),(5,9)]),
  ([0],[(5,3),(7,5)]),
  ([0],[(5,3),(11,5)]),
  ([0],[(5,5),(3,5)]),
  ([0],[(5,6),(1,3)]),
  ([0],[(5,9)]),
  ([0],[(7,5)]),
  ([0],[(11,5)]),
  ([1],[]),
  ([1],[(2,2)]),
  ([1],[(2,3),(5,3)]),
  ([1],[(2,3),(5,5)]),
  ([1],[(2,3),(5,6)]),
  ([1],[(2,3),(5,9)]),
  ([1],[(2,3),(7,5)]),
  ([1],[(2,3),(11,5)]),
  ([1],[(2,5)]),
  ([1],[(2,5),(3,5)]),
  ([1],[(2,6),(1,3)]),
  ([1],[(2,9)]),
  ([1],[(4,5)]),
  ([1],[(8,5)]),
  ([2],[(4,3)]),
  ([2],[(6,3)]),
  ([2],[(10,3),(5,3)]),
  ([2],[(10,3),(5,5)]),
  ([2],[(10,3),(5,9)]),
  ([2],[(10,3),(11,5)]),
  ([2],[(10,9)]),
  ([2],[(12,5)]),
  ([3],[]),
  ([3],[(2,1),(5,3)]),
  ([3],[(2,1),(5,5)]),
  ([3],[(2,1),(5,6)]),
  ([3],[(2,1),(5,9)]),
  ([3],[(2,1),(7,5)]),
  ([3],[(2,1),(11,5)]),
  ([3],[(2,3)]),
  ([3],[(2,3),(3,5)]),
  ([3],[(2,4),(1,3)]),
  ([3],[(2,7)]),
  ([5],[(2,1)]),
  ([5],[(2,1),(3,5)]),
  ([5],[(2,2),(1,3)]),
  ([5],[(2,5)]),
  ([5],[(3,3),(2,5)]),
  ([5],[(3,3),(6,5)]),
  ([5],[(3,6),(5,3)]),
  ([5],[(3,6),(5,5)]),
  ([5],[(3,6),(5,6)]),
  ([5],[(3,6),(5,9)]),
  ([5],[(3,6),(7,5)]),
  ([5],[(3,6),(11,5)]),
  ([5],[(3,8),(3,5)]),
  ([5],[(3,9),(1,3)]),
  ([5],[(3,12)]),
  ([7],[(2,3)]),
  ([7],[(3,3)]),
  ([7],[(4,3),(3,5)]),
  ([7],[(4,7)]),
  ([7],[(5,3),(1,3)]),
  ([7],[(10,3),(5,3)]),
  ([7],[(10,3),(5,5)]),
  ([7],[(10,3),(5,6)]),
  ([7],[(10,3),(5,9)]),
  ([7],[(10,3),(7,5)]),
  ([7],[(10,3),(11,5)]),
  ([7],[(10,5),(3,5)]),
  ([7],[(10,6),(1,3)]),
  ([7],[(10,9)]),
  ([7],[(12,5)]),
  ([7],[(16,5)]),
  ([9],[(2,1)]),
  ([9],[(4,3)]),
  ([11],[(3,3)]),
  ([13],[(4,3)]),
  ]

theorem contexts_checked : cert.states.all (fun s => contexts.contains (context s.1 s.2)) = true := by decide

theorem context_mem (l : List Nat) (r : List Block) (hs : Good cert (l,r)) : context l r ∈ contexts := by
  have h := List.all_eq_true.mp contexts_checked (pref l,pref r) hs.1
  have h := List.contains_iff_mem.mp h
  simpa [context,pref,List.take_take] using h

theorem bridge (v : Bool) (l : List Nat) (r : List Block) (hs : Good cert (l,r)) : Realizes v l r := by
  have h := context_mem l r hs
  cases l with
  | nil =>
    cases r with
    | nil =>
      exact local000 v
    | cons a t =>
      cases t with
      | nil =>
        rcases a with ⟨r0,s0⟩
        simp [context,contexts] at h
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact local001 v
        · exact local005 v
        · exact local009 v
      | cons b rt =>
        rcases a with ⟨r0,s0⟩
        rcases b with ⟨r1,s1⟩
        simp [context,contexts] at h
        rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
        · exact local002 v rt
        · exact local003 v rt
        · exact local004 v rt
        · exact local006 v rt
        · exact local007 v rt
        · exact local008 v rt
  | cons k lt =>
    cases r with
    | nil =>
      simp [context,contexts] at h
      rcases h with rfl | rfl | rfl
      · exact local010 v lt
      · exact local023 v lt
      · exact local045 v lt
    | cons a t =>
      cases t with
      | nil =>
        rcases a with ⟨r0,s0⟩
        simp [context,contexts] at h
        rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
        · exact local011 v lt
        · exact local020 v lt
        · exact local021 v lt
        · exact local022 v lt
        · exact local024 v lt
        · exact local031 v lt
        · exact local034 v lt
        · exact local035 v lt
        · exact local036 v lt
        · exact local037 v lt
        · exact local038 v lt
        · exact local043 v lt
        · exact local044 v lt
        · exact local052 v lt
        · exact local055 v lt
        · exact local056 v lt
        · exact local059 v lt
        · exact local070 v lt
        · exact local071 v lt
        · exact local072 v lt
        · exact local074 v lt
        · exact local084 v lt
        · exact local085 v lt
        · exact local086 v lt
        · exact local087 v lt
        · exact local088 v lt
        · exact local089 v lt
        · exact local090 v lt
      | cons b rt =>
        rcases a with ⟨r0,s0⟩
        rcases b with ⟨r1,s1⟩
        simp [context,contexts] at h
        rcases h with ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
        · exact local012 v lt rt
        · exact local013 v lt rt
        · exact local014 v lt rt
        · exact local015 v lt rt
        · exact local016 v lt rt
        · exact local017 v lt rt
        · exact local018 v lt rt
        · exact local019 v lt rt
        · exact local025 v lt rt
        · exact local026 v lt rt
        · exact local027 v lt rt
        · exact local028 v lt rt
        · exact local029 v lt rt
        · exact local030 v lt rt
        · exact local032 v lt rt
        · exact local033 v lt rt
        · exact local039 v lt rt
        · exact local040 v lt rt
        · exact local041 v lt rt
        · exact local042 v lt rt
        · exact local046 v lt rt
        · exact local047 v lt rt
        · exact local048 v lt rt
        · exact local049 v lt rt
        · exact local050 v lt rt
        · exact local051 v lt rt
        · exact local053 v lt rt
        · exact local054 v lt rt
        · exact local057 v lt rt
        · exact local058 v lt rt
        · exact local060 v lt rt
        · exact local061 v lt rt
        · exact local062 v lt rt
        · exact local063 v lt rt
        · exact local064 v lt rt
        · exact local065 v lt rt
        · exact local066 v lt rt
        · exact local067 v lt rt
        · exact local068 v lt rt
        · exact local069 v lt rt
        · exact local073 v lt rt
        · exact local075 v lt rt
        · exact local076 v lt rt
        · exact local077 v lt rt
        · exact local078 v lt rt
        · exact local079 v lt rt
        · exact local080 v lt rt
        · exact local081 v lt rt
        · exact local082 v lt rt
        · exact local083 v lt rt

/-- A positive-cost macro path of arbitrary length lifts to the literal
    partial machine, including at both infinite blank boundaries. -/
theorem live (v : Bool) (k : Nat) :
    ∃ (t : Nat) (s : Stacks) (z : Z0), k ≤ t ∧ Good cert s ∧
      run0 (table v) t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg s) := by
  induction k with
  | zero =>
    exact ⟨0,([],[]),⟨0,[],[]⟩,by omega,start_good,rfl,⟨rfl,rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨t,⟨l,r⟩,z,ht,hg,hr,he⟩ := ih
    obtain ⟨p,hp,hg'⟩ := step_good (l,r) hg
    obtain ⟨n,z',hn,hr',he'⟩ := bridge v l r hg p hp
    obtain ⟨w,hw,hew⟩ := equiv_run (table v) n (equiv_symm he) hr'
    exact ⟨t+n,execute p l r,w,by omega,hg',join0 hr hw,equiv_trans (equiv_symm hew) he'⟩

#print axioms bridge
#print axioms live

end BB6.Agent2Raw132LDRunBridge
