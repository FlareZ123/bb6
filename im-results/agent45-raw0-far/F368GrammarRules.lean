import F368GrammarEval
import F368TracePerturb
namespace F368
namespace Grammar
open NestedFatal (word)
open TraceChecker (Rule)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def rawTokens : List Tok → List Bool
  | [] => [false,true,false,true]
  | x::w => bits x ++ rawTokens w

theorem gTape_raw (w : List Tok) : gTape w = pre (rawTokens w) blank := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [gTape,rawTokens,pre_append,← ih]

def splitBlocks : List Tok → List Bool × List Tok
  | .u::w => let (a,b) := splitBlocks w; (false::a,b)
  | .v::w => let (a,b) := splitBlocks w; (true::a,b)
  | w => ([],w)

theorem gTape_split (w : List Tok) :
    gTape w = word (splitBlocks w).1 (gTape (splitBlocks w).2) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | u => simp only [splitBlocks,gTape,NestedFatal.word_cons,bits,if_false,Bool.false_eq_true,← ih]
    | v => simp only [splitBlocks,gTape,NestedFatal.word_cons,bits,if_true,← ih]
    | capB => rfl
    | c => rfl
    | b => rfl

def scanPhase (p : Bool) : Scan := if p then .P else .D

theorem entry_phase (p : Bool) (w : List Tok) (r : Tape) :
    entry (scanPhase p) w r = d (blockLeft p (pre (rawTokens w) blank)) r := by
  rw [← gTape_raw]
  cases p <;> rfl

/-- Construct a source-level suffix Rule, with the normalized suffix token
    word alongside it. The source proof is a field of the computation. -/
def makeRule (fuel : Nat) (p : Bool) (s : List Tok) : Option (Rule × List Tok) := do
  let h ← evalCert fuel (scanPhase p) s
  let v := splitBlocks h.out
  return (⟨rawTokens s,p,v.1,rawTokens v.2,h.ticks,fun r => by
    rw [← entry_phase,← gTape_raw,← gTape_split]
    exact h.sound r⟩,v.2)

def makeRules (fuel : Nat) : List Bool → List Tok → Option (List Rule × List Tok)
  | [],s => some ([],s)
  | p::ps,s => do
    let (r,t) ← makeRule fuel p s
    let (rs,u) ← makeRules fuel ps t
    return (r::rs,u)

def ruleArray (fuel : Nat) (ps : List Bool) (s : List Tok) : Array Rule :=
  match makeRules fuel ps s with
  | none => #[]
  | some (rs,_) => rs.toArray

theorem path_to_run {n : Nat} {l l' : Tape} (h : ValuationHazard.InnerPath n l l') :
    ∃ t, run t (a l blank) = some (a l' blank) := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cons hr hp ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨_,run_comp (run_comp (ValuationHazard.Ablank _) (hr blank)) ht⟩

#print axioms makeRule
#print axioms path_to_run
end Grammar
end F368
