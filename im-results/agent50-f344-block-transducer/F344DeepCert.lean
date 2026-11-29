import TNFPilot
import SideCycle
import NGramCertificate
import F344DeepSweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344DeepCert
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6Coverage.Agent50Zipper BB6Coverage.Agent50SideCycle

def same (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun i => [false,true].all fun b => decide (p (i,b) = q (i,b))
theorem same_sound (p q : PartialMachine) (h : same p q = true) : p = q := by
  funext slot
  rcases slot with ⟨i,b⟩
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hb : b ∈ [false,true] := by cases b <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp hi b hb)

def moves : List Move := (List.finRange 6).flatMap fun q =>
  [false,true].flatMap fun w => [false,true].map fun r => ⟨w,r,q⟩
theorem moves_mem (mv : Move) : mv ∈ moves := by
  rcases mv with ⟨w,r,q⟩
  unfold moves
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_finRange q,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w,by cases w <;> simp,?_⟩
  exact List.mem_map.mpr ⟨r,by cases r <;> simp,rfl⟩

def start : Z := ⟨0,0,[],[]⟩
theorem start_embed : embed start = blank := by
  unfold embed start blank
  congr 1
  funext x
  simp [atCell]

def query (p : PartialMachine) (n : Nat) : Option Slot :=
  (zrun p n start).map fun z => (z.q,z.l.headD false)

theorem query_sound (p : PartialMachine) (n : Nat) (s : Slot)
    (h : query p n = some s) : ∃ c, knownRun p n = some c ∧ readSlot c = s := by
  unfold query at h
  cases hz : zrun p n start with
  | none => simp [hz] at h
  | some z =>
    have hr := zrun_sound p (weightedTNFDefaultCompletion p)
      (weightedTNFDefaultCompletion_compatible p) n start z hz
    rw [start_embed] at hr
    rw [← weightedTNFKnownRun_eq_defaultRun] at hr
    refine ⟨embed z,hr,?_⟩
    simpa only [hz,Option.map_some,read_embed,Option.some.injEq] using h

def reaches (p : PartialMachine) (n : Nat) (s : Slot) : Bool :=
  decide (p initialSlot = some (some ⟨true,true,1⟩)) &&
    decide (query p n = some s) && decide (p s = none) && weightOK p s n 7014

theorem reaches_sound (p : PartialMachine) (n : Nat) (s : Slot)
    (h : reaches p n s = true) :
    p initialSlot = some (some ⟨true,true,1⟩) ∧
    ∃ c, knownRun p n = some c ∧ readSlot c = s ∧ p s = none ∧
      ∀ d ∈ possibleDelays (refine p s none) 0, d+n+1 ≤ 7014 := by
  simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨c,hr,hs⟩ := query_sound p n s h.1.1.2
  exact ⟨h.1.1.1,c,hr,hs,h.1.2,weightOK_sound p s n 7014 h.2⟩

inductive Leaf where
  | last (n : Nat) (s : Slot)
  | side (entry period : Nat) (right : Bool) (boundary : Int)
  | ngram (c : BB6.Agent1NGram.Cert)
  | deep

def check (p : PartialMachine) : Leaf → Bool
  | .last n s => reaches p n s && restOK p s
  | .side e k r b => decide (0 < k) && fastSideCycleCheck p e k r b
  | .ngram c => BB6.Agent1NGram.check p c
  | .deep => same p BB6.Agent50F344DeepSweep.table

theorem sound (p : PartialMachine) (leaf : Leaf) (h : check p leaf = true) :
    ∀ m, compatible p m → WeightedBound 7014 m := by
  cases leaf with
  | last n s =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨hf,c,hr,hs,hu,hw⟩ := reaches_sound p n s h.1
    apply last_hole_sound 7014 p n c hf hr
    · simpa only [hs] using hu
    · simpa only [hs] using restOK_sound p s h.2
    · simpa only [hs] using hw
  | side e k r b =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    intro m hm
    exact weighted_never 7014 m (fastSideCycleCheck_sound p e k r b h.1 h.2 m hm)
  | ngram c =>
    intro m hm
    exact weighted_never 7014 m (BB6.Agent1NGram.never p c h m hm)
  | deep =>
    have he := same_sound p _ h
    intro m hm
    rw [he] at hm
    exact weighted_never 7014 m (BB6.Agent50F344DeepSweep.never m hm)

structure Split where
  n : Nat
  s : Slot
  witness : Move → Leaf

def splitCheck (p : PartialMachine) (sp : Split) : Bool :=
  reaches p sp.n sp.s && moves.all fun mv => check (refine p sp.s (some mv)) (sp.witness mv)

theorem splitSound (p : PartialMachine) (sp : Split) (h : splitCheck p sp = true) :
    ∀ m, compatible p m → WeightedBound 7014 m := by
  simp only [splitCheck,Bool.and_eq_true] at h
  obtain ⟨hf,c,hr,hs,hu,hw⟩ := reaches_sound p sp.n sp.s h.1
  intro m hm
  have hc := compatible_refine p m sp.s hm
  cases ht : m sp.s with
  | none =>
    apply first_hole_weighted_halt 7014 p sp.n c hf hr
    · simpa only [hs] using hu
    · simpa only [hs] using hw
    · simpa only [hs,ht] using hc
  | some mv =>
    have hleaf := List.all_eq_true.mp h.2 mv (moves_mem mv)
    exact sound _ _ hleaf m (by simpa only [ht] using hc)

#print axioms splitSound
end BB6.Agent50F344DeepCert
