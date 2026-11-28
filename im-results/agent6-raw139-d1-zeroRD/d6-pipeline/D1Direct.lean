import D1PackedTable
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1Direct
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot
open BB6.Agent6TNFGraph BB6.Agent6NormalizedPrefix BB6.Agent6D1PackedTree
open BB6Coverage.Agent13PackedZipper BB6.Agent3PackedCycle BB6Coverage.Agent50SideCycle
open BB6.Agent6D1PackedTable

/-- A direct transition over packed tape halves, avoiding a Move allocation and
    a chain of function-valued partial-table updates on each primitive step. -/
def stepD (x : Nat) (z : H) : Option H :=
  let v := digit x (2*z.p.q.val+z.p.l%2)
  if v < 24 then
    let q : Fin 6 := ⟨v/4%6, by omega⟩
    let w := v/2%2
    if v%2=1 then
      some ⟨⟨q,z.p.r%2 + 2*(w+2*(z.p.l/2)),z.p.r/2⟩,z.h+1⟩
    else
      some ⟨⟨q,z.p.l/2,w+2*z.p.r⟩,z.h-1⟩
  else none

theorem bool_mod (n : Nat) : (n%2 == 1).toNat = n%2 := by
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h|h <;> simp [h]

theorem step_eq (x : Nat) (z : H) : stepD x z = stepH (table x) z := by
  unfold stepD stepH table idx readP
  rw [bool_mod]
  dsimp only
  let v := digit x (2 * z.p.q.val + z.p.l % 2)
  change (if v < 24 then _ else _) = ((decode v).bind id).map _
  by_cases hv : v < 24
  · simp only [decode,hv,ite_true,Option.bind_some,id_eq,Option.map_some,moveH,moveP]
    have hw : (decide (v/2%2=1)).toNat = v/2%2 := by
      have h : v/2%2 = 0 ∨ v/2%2 = 1 := by omega
      rcases h with h|h <;> simp [h]
    rw [hw]
    by_cases hr : v%2=1 <;> simp [v] at hr ⊢ <;> simp [hr]
  · simp [decode,hv]

def runD (x : Nat) : Nat → H → Option H
  | 0,z => some z
  | n+1,z => (stepD x z).bind (runD x n)

theorem run_eq (x n : Nat) (z : H) : runD x n z = runH (table x) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [runD, runH, step_eq]
    cases stepH (table x) z with
    | none => rfl
    | some z => exact ih z

def windowD (x : Nat) (right : Bool) (boundary : Int) : Nat → H → Option H
  | 0,z => some z
  | n+1,z => if side right boundary z.h then (stepD x z).bind (windowD x right boundary n) else none

theorem window_eq (x : Nat) (r : Bool) (b : Int) (n : Nat) (z : H) :
    windowD x r b n z = windowH (table x) r b n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [windowD, windowH, step_eq]
    split
    · cases stepH (table x) z with
      | none => rfl
      | some z => exact ih z
    · rfl

def advanceD (x t : Nat) (z : H) (n : Nat) : Option H :=
  if t ≤ n then runD x (n-t) z else runD x n startH

theorem advance_eq (x t : Nat) (z : H) (n : Nat) :
    advanceD x t z n = advanceH (table x) t z n := by
  simp only [advanceD,advanceH,run_eq]

def leafD (B x t : Nat) (z : H) : Audit → Bool
  | .last n s => match advanceD x t z n with
    | none => false
    | some c => queryH B (table x) n s c && restOK (table x) s
  | .cycle e k r b => decide (0 < k) && (match advanceD x t z e with
    | none => false
    | some c => match windowD x r b k c with
      | none => false
      | some d => tailH r b c d)
  | a => BB6.Agent10ZipAudit.zipCheck B (table x) a

theorem leaf_eq (B x t : Nat) (z : H) (a : Audit) :
    leafD B x t z a = leafH B (table x) t z a := by
  cases a <;> simp only [leafD,leafH,advance_eq,window_eq] <;> rfl

def fast (B x cut t : Nat) (z : H) : Tree B → Bool
  | .closed a => leafD B x t z a
  | .graph n mask => match advanceD x t z n with
    | none => false
    | some c => mask.testBit c.p.q.val && graphOK (table x) mask
  | .covered q _ => tableOK (table x) q
  | .split n s kids => match advanceD x t z n with
    | none => false
    | some c => queryH B (table x) n s c && allMoves (fun mv =>
        if mv.next.val ≤ cut then fast B (update x s mv)
          (max cut (mv.next.val+1)) n c (kids mv) else true)
termination_by structural a => a

theorem fast_eq (B x cut t : Nat) (z : H) (a : Tree B) :
    fast B x cut t z a = BB6.Agent6D1PackedTable.fast B x cut t z a := by
  induction a generalizing x cut t z with
  | closed a => exact leaf_eq B x t z a
  | graph n mask => simp only [fast, BB6.Agent6D1PackedTable.fast,advance_eq]; rfl
  | covered q safe => rfl
  | split n s kids ih =>
    simp only [fast, BB6.Agent6D1PackedTable.fast,advance_eq]
    cases h : advanceH (table x) t z n with
    | none => rfl
    | some c =>
      simp only
      congr 1
      apply congrArg allMoves
      funext mv
      split
      · exact ih mv _ _ _ _
      · rfl

def fastRoot (B x cut : Nat) (tree : Tree B) : Bool := fast B x cut 0 startH tree

theorem cover (B : Nat) (xs : List Nat) (x cut : Nat) (tree : Tree B)
    (ht : tableOK (table x) (FAR.fromCodes xs) = true)
    (hs : BB6.Agent6D1TreeTools.supportOK (FAR.fromCodes xs) cut = true) (hc : 0 < cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (h : fastRoot B x cut tree = true) : Cover (WeightedBound B) (FAR.fromCodes xs) :=
  BB6.Agent6D1PackedTable.cover B xs x cut tree ht hs hc hf (by simpa only [fastRoot,fast_eq,BB6.Agent6D1PackedTable.fastRoot] using h)

#print axioms cover
end BB6.Agent6D1Direct
