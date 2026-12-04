import PairedGapExit
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Linear output tokens: X=01 and K=01011. -/
inductive OutToken where
  | alt | cross
deriving DecidableEq, Repr

def OutToken.bits : OutToken → List Bool
  | .alt => x
  | .cross => jOut

def outWord : List OutToken → List Bool
  | [] => []
  | t::ts => t.bits ++ outWord ts

def outRank : List OutToken → Nat
  | [] => 0
  | .alt::ts => outRank ts
  | .cross::ts => outRank ts + 1

/-- Pending suffix 1 or 101 not yet matched to a five-bit J. -/
inductive Pending where
  | nil | one | short
deriving DecidableEq, Repr

def Pending.bits : Pending → List Bool
  | .nil => []
  | .one => [true]
  | .short => [true,false,true]

def Pending.rank : Pending → Nat
  | .nil => 0
  | _ => 1

inductive CarryCode where
  | nil | one | last
  | alt (tail : CarryCode)
  | cross (tail : CarryCode)
deriving DecidableEq, Repr

def CarryCode.input : CarryCode → List Bool
  | .nil => []
  | .one => [true]
  | .last => [true,false,true]
  | .alt w => x ++ w.input
  | .cross w => j ++ w.input

def CarryCode.crossCount : CarryCode → Nat
  | .nil | .one | .last => 0
  | .alt w => w.crossCount
  | .cross w => w.crossCount + 1

def CarryCode.ending : CarryCode → Pending
  | .nil => .nil
  | .one => .one
  | .last => .short
  | .alt w | .cross w => w.ending

def CarryCode.rank (w : CarryCode) : Nat := w.crossCount + w.ending.rank

/-- Parse a whole output tape from left to right with only three pending states.
    The input is the token word, not a bounded prefix. -/
def parseOutput : Pending → List OutToken → CarryCode
  | .nil, [] => .nil
  | .one, [] => .one
  | .short, [] => .last
  | .nil, .alt::ts => .alt (parseOutput .nil ts)
  | .nil, .cross::ts => .alt (.alt (parseOutput .one ts))
  | .one, .alt::ts => parseOutput .short ts
  | .one, .cross::ts => .cross (parseOutput .one ts)
  | .short, .alt::ts => .cross (parseOutput .nil ts)
  | .short, .cross::ts => .cross (.alt (parseOutput .one ts))

theorem parseOutput_input (p : Pending) (ts : List OutToken) :
    (parseOutput p ts).input = p.bits ++ outWord ts := by
  induction ts generalizing p with
  | nil => cases p <;> rfl
  | cons t ts ih =>
    cases p <;> cases t <;>
      simp only [parseOutput, CarryCode.input, ih, Pending.bits, outWord,
        OutToken.bits, List.append_assoc] <;> rfl

theorem parseOutput_rank (p : Pending) (ts : List OutToken) :
    (parseOutput p ts).rank = p.rank + outRank ts := by
  induction ts generalizing p with
  | nil => cases p <;> rfl
  | cons t ts ih =>
    cases p <;> cases t <;>
      simp only [parseOutput, CarryCode.rank, CarryCode.crossCount, CarryCode.ending,
        Pending.rank, outRank] at ih ⊢
    all_goals first
      | exact ih _
      | have h0 := ih .nil; have h1 := ih .one; have h2 := ih .short
        simp only [Pending.rank] at h0 h1 h2
        omega

/-- A terminal one consumes one separator of the original output tape.
    This is a strict rank decrease even when the tape length grows. -/
theorem parseOutput_terminal_rank (ts : List OutToken)
    (h : (parseOutput .nil ts).ending = .one) :
    (parseOutput .nil ts).crossCount + 1 = outRank ts := by
  have hr := parseOutput_rank .nil ts
  simp only [CarryCode.rank, h, Pending.rank, Nat.zero_add] at hr
  exact hr

theorem parseOutput_alt_end (p : Pending) (ts : List OutToken) :
    (parseOutput p (ts ++ [.alt])).ending ≠ .one := by
  induction ts generalizing p with
  | nil => cases p <;> decide
  | cons t ts ih =>
    cases p <;> cases t <;> simp only [List.cons_append, parseOutput, CarryCode.ending]
    all_goals exact ih _

theorem parseOutput_cross_end (p : Pending) (ts : List OutToken) :
    (parseOutput p (ts ++ [.cross])).ending = .one := by
  induction ts generalizing p with
  | nil => cases p <;> rfl
  | cons t ts ih =>
    cases p <;> cases t <;> simp only [List.cons_append, parseOutput, CarryCode.ending]
    all_goals exact ih _

def CarryCode.toLinear : CarryCode → Option LinearCode
  | .nil => some .nil
  | .last => some .last
  | .one => none
  | .alt w => w.toLinear.map LinearCode.alt
  | .cross w => w.toLinear.map LinearCode.cross

theorem CarryCode.linear_of_end {w : CarryCode} (h : w.ending ≠ .one) :
    ∃ l : LinearCode, w.toLinear = some l ∧ w.input = l.input := by
  induction w with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | last => exact ⟨.last, rfl, rfl⟩
  | one => exact False.elim (h rfl)
  | alt w ih =>
    obtain ⟨l, hl, hw⟩ := ih h
    exact ⟨.alt l, by simp only [CarryCode.toLinear, hl, Option.map_some],
      by simp only [CarryCode.input, LinearCode.input, hw]⟩
  | cross w ih =>
    obtain ⟨l, hl, hw⟩ := ih h
    exact ⟨.cross l, by simp only [CarryCode.toLinear, hl, Option.map_some],
      by simp only [CarryCode.input, LinearCode.input, hw]⟩

/-- All concatenations of output tokens ending in X have a new linear
    right exit, without any nonlinear terminal carry. -/
theorem output_ending_alt_exit (v : Variant) (ts : List OutToken) :
    ∃ l : LinearCode, l.input = outWord (ts ++ [.alt]) ∧
      RightExit v B (outWord (ts ++ [.alt])) l.cost C l.output := by
  obtain ⟨l, _, hl⟩ := CarryCode.linear_of_end (parseOutput_alt_end .nil ts)
  have he := parseOutput_input .nil (ts ++ [.alt])
  simp only [Pending.bits, List.nil_append] at he
  rw [hl] at he
  refine ⟨l, he, ?_⟩
  rw [← he]
  exact l.right_exit v

/-- Ending in K forces the terminal-one branch with one less separator. -/
theorem output_ending_cross_reentry (ts : List OutToken) :
    ∃ w : CarryCode, w.input = outWord (ts ++ [.cross]) ∧
      w.ending = .one ∧ w.crossCount + 1 = outRank (ts ++ [.cross]) := by
  let w := parseOutput .nil (ts ++ [.cross])
  refine ⟨w, ?_, parseOutput_cross_end .nil ts, ?_⟩
  · exact parseOutput_input .nil _
  · exact parseOutput_terminal_rank _ (parseOutput_cross_end .nil ts)

def LinearCode.outputTokens : LinearCode → List OutToken
  | .nil => [.alt]
  | .last => [.cross]
  | .alt w => .alt :: w.outputTokens
  | .cross w => .cross :: w.outputTokens

theorem LinearCode.outputTokens_correct (l : LinearCode) :
    outWord l.outputTokens = l.output := by
  induction l with
  | nil => rfl
  | last => rfl
  | alt l ih => simp only [LinearCode.outputTokens, outWord, OutToken.bits, LinearCode.output, ih]
  | cross l ih => simp only [LinearCode.outputTokens, outWord, OutToken.bits, LinearCode.output, ih]

#print axioms parseOutput_input
#print axioms parseOutput_rank
#print axioms output_ending_alt_exit
#print axioms output_ending_cross_reentry
#print axioms LinearCode.outputTokens_correct
end BB6.Agent43.PairedGapSweep
