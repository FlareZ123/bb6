import Raw54FARChoice
import ZipPrefixAudit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.ChoiceAudit
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit
open BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent10ZipAudit
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.OneRDBankAudit
open BB6.Agent48PrefixAudit
open BB6.Agent47PartialAudit

/-- The certificate check is factored out: the tree checks only membership
    in the Cartesian choice envelope, with a separately proved bank. -/
def check (bank : Array Envelope) (B : Nat) (p : PartialMachine) : BankAudit → Bool
  | .unresolved => true
  | .last n s => zipQueryOK B p n s && restOK p s
  | .cycle e k r b => decide (0 < k) && zipCycle p e k r b
  | .far i => match bank[i]? with
    | none => false
    | some env => env.accepts p
  | .split n s kids => zipQueryOK B p n s &&
      allMoves (fun mv => check bank B (refine p s (some mv)) (kids mv))
termination_by structural t => t

/-- A verified prefix is threaded through the first-hole tree. -/
def checkAt (bank : Array Envelope) (B : Nat) (p : PartialMachine) (t : Nat) (z : Z) : BankAudit → Bool
  | .unresolved => true
  | .last n s => match advance p t z n with
    | none => false
    | some c => queryAt B p n s c && restOK p s
  | .cycle e k r b => decide (0 < k) && cycleAt p t z e k r b
  | .far i => match bank[i]? with
    | none => false
    | some env => env.accepts p
  | .split n s kids => match advance p t z n with
    | none => false
    | some c => queryAt B p n s c &&
      allMoves (fun mv => checkAt bank B (refine p s (some mv)) n c (kids mv))
termination_by structural a => a

theorem checkAt_eq (bank : Array Envelope) (B : Nat) (p : PartialMachine) (a : BankAudit)
    (t : Nat) (z : Z) (h : zrun p t start = some z) :
    checkAt bank B p t z a = check bank B p a := by
  induction a generalizing p t z with
  | unresolved => rfl
  | last n s =>
    rw [checkAt,check,advance_eq p t z h]
    cases hr : zrun p n start with
    | none => simp [zipQueryOK,zipRead,hr]
    | some c => simp only [queryAt_eq B p n s c hr]
  | cycle e k r b => simp only [checkAt,check,cycleAt_eq p t z e k r b h]
  | far i => rfl
  | split n s kids ih =>
    rw [checkAt,check,advance_eq p t z h]
    cases hr : zrun p n start with
    | none => simp [zipQueryOK,zipRead,hr]
    | some c =>
      simp only [queryAt_eq B p n s c hr]
      by_cases hq : zipQueryOK B p n s = true
      · have hq' : queryAt B p n s c = true := (queryAt_eq B p n s c hr).trans hq
        have hu := queryAt_hole B p n s c hq'
        simp only [hq,Bool.true_and]
        apply congrArg allMoves
        funext mv
        exact ih mv (refine p s (some mv)) n c (refineRun p s mv hu n start c hr)
      · have hf : zipQueryOK B p n s = false := Bool.eq_false_iff.mpr hq
        simp only [hf,Bool.false_and]

def prefixCheck (bank : Array Envelope) (B : Nat) (p : PartialMachine) (a : BankAudit) : Bool :=
  checkAt bank B p 0 start a

theorem prefixCheck_eq (bank : Array Envelope) (B : Nat) (p : PartialMachine) (a : BankAudit) :
    prefixCheck bank B p a = check bank B p a := checkAt_eq bank B p a 0 start rfl

/-- Each array entry is checked once, independently of its number of uses. -/
def verified (bank : Array Envelope) : Prop := ∀ (i : Nat) (e : Envelope), bank[i]? = some e → e.check = true

theorem verified_of_all (bank : Array Envelope) (h : bank.toList.all Envelope.check = true) : verified bank := by
  intro i e he
  apply List.all_eq_true.mp h e
  have hh : bank.toList[i]? = some e := by simpa using he
  exact List.mem_of_getElem? hh

theorem sound (bank : Array Envelope) (B : Nat) (p : PartialMachine) (a : BankAudit)
    (hb : verified bank) (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) (hc : check bank B p a = true) :
    ∀ m, compatible p m → WeightedBound B m ∨
      ∃ e ∈ bankResiduals p a, compatible e.2 m := by
  induction a generalizing p with
  | unresolved =>
      intro m hm
      exact Or.inr ⟨([],p), by simp [bankResiduals], hm⟩
  | last n s =>
      intro m hm
      have hc' : zipCheck B p (.last n s) = true := by simpa only [check,zipCheck] using hc
      exact Or.inl ((certifiedZip B p (.last n s) hf hno hc').sound m hm)
  | cycle e k r b =>
      intro m hm
      have hc' : zipCheck B p (.cycle e k r b) = true := by simpa only [check,zipCheck] using hc
      exact Or.inl ((certifiedZip B p (.cycle e k r b) hf hno hc').sound m hm)
  | far i =>
      intro m hm
      cases he : bank[i]? with
      | none => simp [check,he] at hc
      | some env =>
          have ha : env.accepts p = true := by simpa only [check,he] using hc
          exact Or.inl (weighted_never B m (env.never (hb i env he) p ha m hm))
  | split n s kids ih =>
      have hv : zipQueryOK B p n s = true ∧
          allMoves (fun mv => check bank B (refine p s (some mv)) (kids mv)) = true := by
        simpa only [check,Bool.and_eq_true] using hc
      obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hv.1
      intro m hm
      cases ht : m s with
      | none =>
        cases hr : knownRun p n with
        | none => simp [hr] at hread
        | some c =>
          have hs : readSlot c = s := by simpa [hr] using hread
          have hc : compatible (refine p s none) m := by simpa [ht] using compatible_refine p m s hm
          exact Or.inl (first_hole_weighted_halt B p n c hf hr
            (by simpa [hs] using hhole) (by simpa [hs] using weightOK_sound p s n B hw) m
            (by simpa [hs] using hc))
      | some mv =>
        have hc : compatible (refine p s (some mv)) m := by simpa [ht] using compatible_refine p m s hm
        have hk := allMoves_sound _ hv.2 mv
        have hf' := refine_preserves_firstOne p s (some mv) hhole hf
        have hn' := weightedTNFNoAssignedHalt_refine p s mv hno
        rcases ih mv (refine p s (some mv)) hf' hn' hk m hc with h | ⟨e,he,hem⟩
        · exact Or.inl h
        · exact Or.inr ⟨(mv::e.1,e.2), List.mem_flatMap.mpr
            ⟨mv,auditMoves_complete mv,List.mem_map.mpr ⟨e,he,rfl⟩⟩,hem⟩

/-- A partial source audit and a proof bank jointly give the final bound. -/
theorem close {bank : Array Envelope} {a b : Nat} {p : PartialMachine} {t : BankAudit}
    {ks : List (List (Option Transition))} (hab : a ≤ b)
    (hb : verified bank) (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) (hc : prefixCheck bank a p t = true)
    (hkeys : ∀ k ∈ residualKeys p t, k ∈ ks) (hres : CoveredKeys b ks) :
    Cover (WeightedBound b) p := by
  apply Cover.leaf
  intro m hm
  rw [prefixCheck_eq] at hc
  rcases sound bank a p t hb hf hno hc m hm with h | ⟨e,he,hem⟩
  · intro k d hk hd
    exact Nat.le_trans (h k d hk hd) hab
  · have hk : key e.2 ∈ ks := hkeys _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    have cv := hres _ hk
    rw [fromKey_key] at cv
    exact cv.sound m hem

#print axioms checkAt_eq
#print axioms verified_of_all
#print axioms sound
#print axioms close
end BB6.Agent8Raw54.ChoiceAudit
