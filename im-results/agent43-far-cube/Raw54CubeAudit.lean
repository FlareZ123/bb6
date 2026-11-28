import Raw54FarCube
import ZipThreeHoleAudit
import PartialAudit

namespace BB6Coverage.FAR.Cube
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent47PartialAudit
open BB6Coverage.Agent10ZipAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Checked where
  rev : Bool
  d : Nat
  cert : Data d
  masks : Array Nat
  checked : cubeCheck cert masks = true

def Checked.matches (c : Checked) (p : PartialMachine) : Bool :=
  inCube c.masks (if c.rev then reflectPartial p else p)

theorem Checked.never (c : Checked) (p : PartialMachine) (h : c.matches p = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  cases hr : c.rev
  · exact cube_never c.cert c.masks p c.checked (by simpa [Checked.matches,hr] using h) m hm
  · exact reflectNever m (cube_never c.cert c.masks (reflectPartial p) c.checked
      (by simpa [Checked.matches,hr] using h) (reflectTable m) (reflectCompatible p m hm))

inductive Audit (B : Nat) where
  | unresolved
  | last (n : Nat) (s : Slot)
  | cycle (entry period : Nat) (right : Bool) (boundary : Int)
  | cube (index : Nat)
  | covered (p : PartialMachine) (safe : ∀ m, compatible p m → WeightedBound B m)
  | split (n : Nat) (s : Slot) (kids : Move → Audit B)

def check (bank : Array Checked) (B : Nat) (p : PartialMachine) : Audit B → Bool
  | .unresolved => true
  | .last n s => zipQueryOK B p n s && restOK p s
  | .cycle e k r b => decide (0 < k) && zipCycle p e k r b
  | .cube i => match bank[i]? with
    | none => false
    | some c => c.matches p
  | .covered q _ => tableOK p q
  | .split n s kids => zipQueryOK B p n s &&
      allMoves (fun mv => check bank B (refine p s (some mv)) (kids mv))
termination_by structural t => t

def residuals (B : Nat) (p : PartialMachine) : Audit B → List (List Move × PartialMachine)
  | .unresolved => [([],p)]
  | .last _ _ => []
  | .cycle _ _ _ _ => []
  | .cube _ => []
  | .covered _ _ => []
  | .split _ s kids => auditMoves.flatMap fun mv =>
      (residuals B (refine p s (some mv)) (kids mv)).map fun e => (mv :: e.1,e.2)
termination_by structural t => t

def byMove {B} (xs : List (Audit B)) (mv : Move) : Audit B :=
  xs[12*mv.write.toNat+6*mv.right.toNat+mv.next.val]?.getD .unresolved

theorem sound (bank : Array Checked) (B : Nat) (p : PartialMachine) (t : Audit B)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p)
    (h : check bank B p t = true) :
    ∀ m, compatible p m → WeightedBound B m ∨
      ∃ e ∈ residuals B p t, compatible e.2 m := by
  induction t generalizing p with
  | unresolved =>
      intro m hm
      exact Or.inr ⟨([],p), by simp [residuals], hm⟩
  | last n s =>
      intro m hm
      have hc : zipCheck B p (.last n s) = true := by simpa only [check,zipCheck] using h
      exact Or.inl ((certifiedZip B p (.last n s) hf hno hc).sound m hm)
  | cycle e k r b =>
      intro m hm
      have hc : zipCheck B p (.cycle e k r b) = true := by simpa only [check,zipCheck] using h
      exact Or.inl ((certifiedZip B p (.cycle e k r b) hf hno hc).sound m hm)
  | cube i =>
      intro m hm
      cases hb : bank[i]? with
      | none => simp [check,hb] at h
      | some c =>
          have hs : c.matches p = true := by simpa only [check,hb] using h
          exact Or.inl (weighted_never B m (c.never p hs m hm))
  | covered q safe =>
      intro m hm
      have he : p = q := tableOK_sound p q (by simpa only [check] using h)
      subst q
      exact Or.inl (safe m hm)
  | split n s kids ih =>
      have hv : zipQueryOK B p n s = true ∧
          allMoves (fun mv => check bank B (refine p s (some mv)) (kids mv)) = true := by
        simpa only [check,Bool.and_eq_true] using h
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
                (by simpa [hs] using hhole)
                (by simpa [hs] using weightOK_sound p s n B hw) m
                (by simpa [hs] using hc))
      | some mv =>
          have hc : compatible (refine p s (some mv)) m := by simpa [ht] using compatible_refine p m s hm
          have hchild := allMoves_sound _ hv.2 mv
          have hf' := refine_preserves_firstOne p s (some mv) hhole hf
          have hn' := weightedTNFNoAssignedHalt_refine p s mv hno
          rcases ih mv (refine p s (some mv)) hf' hn' hchild m hc with hb | ⟨e,he,hec⟩
          · exact Or.inl hb
          · exact Or.inr ⟨(mv :: e.1,e.2), List.mem_flatMap.mpr
              ⟨mv,auditMoves_complete mv,List.mem_map.mpr ⟨e,he,rfl⟩,hec⟩

theorem close (bank : Array Checked) (B : Nat) (p : PartialMachine) (t : Audit B)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p)
    (h : check bank B p t = true)
    (hres : ∀ e ∈ residuals B p t, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  rcases sound bank B p t hf hno h m hm with hb | ⟨e,he,hec⟩
  · exact hb
  · exact (hres e he).sound m hec

theorem close_empty (bank : Array Checked) (B : Nat) (p : PartialMachine) (t : Audit B)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p)
    (h : check bank B p t = true)
    (hres : residuals B p t = []) : Cover (WeightedBound B) p := by
  apply close bank B p t hf hno h
  intro e he
  rw [hres] at he
  contradiction

#print axioms Checked.never
#print axioms sound
#print axioms close_empty
end BB6Coverage.FAR.Cube
