import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Pump846Debug
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- Literal table 1RB---1RC0LE0RD0LB1LB0RB0LA1LF1LD0LB
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none
def cert : Cert := ⟨857, ⟨0, .lit [], .periodic [false,false,false] [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false] (.lit [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false])⟩, 1, List.replicate 10 Action.step ++ [.right [false] [true,false,false] [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false]) 39] ++ List.replicate 79 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] [] [true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 290 Action.step ++ [.right [false] [true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 39] ++ List.replicate 85 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [] [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 285 Action.step ++ [.right [false] [false,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] (.lit [true]) (.lit [false]) 39] ++ List.replicate 92 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] [] [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 395 Action.step, 534, 1236⟩

def actionName : Action → String
  | .step => "step"
  | .right _ _ _ _ _ _ _ => "right"
  | .left _ _ _ _ _ _ _ => "left"

def firstBadAction : Nat → List Action → PZ → Option (Nat × String)
  | _, [], _ => none
  | i, op :: ops, z =>
      match action table op z with
      | none => some (i, actionName op)
      | some out => firstBadAction (i+1) ops out.z

def wordSummary : Word → String
  | .lit xs => s!"lit({xs.length})"
  | .periodic pre block post => s!"periodic(pre={pre.length},block={block.length},post={wordSummary post})"

def stateSummary (z : PZ) : String :=
  s!"q={z.q.val}; L={wordSummary z.l}; R={wordSummary z.r}"

def actionAt : Nat → List Action → Option Action
  | _, [] => none
  | 0, op :: _ => some op
  | n+1, _ :: ops => actionAt n ops

def stateAfter : Nat → List Action → PZ → Option PZ
  | 0, _, z => some z
  | n+1, [], _ => none
  | n+1, op :: ops, z =>
      match action table op z with
      | none => none
      | some out => stateAfter n ops out.z

def rightChecks (op : Action) (z : PZ) : String :=
  match op with
  | .right lp rp I O L R k =>
      let c1 := decide (z.l = L.push lp)
      let c2 := decide (z.r = .periodic rp I R)
      let c3 := decide (knownRun table k ⟨z.q,lp,rp++I⟩ = some ⟨z.q,lp++O,rp⟩)
      s!"c1={c1}; c2={c2}; c3={c3}; k={k}; actual={stateSummary z}; expectedL={wordSummary (L.push lp)}; expectedR={wordSummary (.periodic rp I R)}"
  | _ => "not a right action"

def traceSummary : String :=
  match traceRun table cert.ops cert.family with
  | none => "traceRun = none"
  | some out =>
      "traceRun = some; a_ok=" ++ toString (decide (out.a = cert.a)) ++
      "; b_ok=" ++ toString (decide (out.b = cert.b)) ++
      "; z_ok=" ++ toString (decide (out.z.norm = (cert.family.grow cert.increment).norm))

#eval cert.entry
#eval (0 < cert.b)
#eval decide (run0 table cert.entry ⟨0,[],[]⟩ = some (cert.family.eval 0))
#eval firstBadAction 0 cert.ops cert.family
#eval (actionAt 381 cert.ops)
#eval ((stateAfter 381 cert.ops cert.family).map stateSummary)
#eval (match (stateAfter 381 cert.ops cert.family), (actionAt 381 cert.ops) with
       | some z, some op => rightChecks op z
       | _, _ => "state/action unavailable")
#eval traceSummary
#eval check table cert

def opsWithSecondRp : List Action :=
  let pre := cert.ops.take 381
  match cert.ops.drop 381 with
  | .right lp rp I O L R k :: rest =>
      pre ++ [.right lp (rp ++ [true,false,false]) I O L R k] ++ rest
  | _ => cert.ops

def traceSummaryForOps (ops : List Action) : String :=
  match traceRun table ops cert.family with
  | none => "traceRun = none"
  | some out =>
      s!"traceRun = some; a={out.a} (expected {cert.a}); b={out.b} (expected {cert.b}); z_ok={decide (out.z.norm = (cert.family.grow cert.increment).norm)}"

#eval (actionAt 10 cert.ops)
#eval (actionAt 381 opsWithSecondRp)
#eval (match (stateAfter 381 opsWithSecondRp cert.family), (actionAt 381 opsWithSecondRp) with
       | some z, some op => rightChecks op z
       | _, _ => "state/action unavailable")
#eval firstBadAction 0 opsWithSecondRp cert.family
#eval traceSummaryForOps opsWithSecondRp
#eval check table { cert with ops := opsWithSecondRp }

#eval (actionAt 753 opsWithSecondRp)
#eval ((stateAfter 753 opsWithSecondRp cert.family).map (fun z => (z.l,z.r)))
#eval (match (stateAfter 753 opsWithSecondRp cert.family), (actionAt 753 opsWithSecondRp) with
       | some z, some op => rightChecks op z
       | _, _ => "state/action unavailable")

def opsWithSecondGap (n : Nat) : List Action :=
  cert.ops.take 91 ++ List.replicate n Action.step ++ cert.ops.drop 381

def secondRightPasses (n : Nat) : Bool :=
  match stateAfter (91+n) (opsWithSecondGap n) cert.family,
        actionAt (91+n) (opsWithSecondGap n) with
  | some z, some op => (action table op z).isSome
  | _, _ => false

def wholeTracePasses (n : Nat) : Bool :=
  (traceRun table (opsWithSecondGap n) cert.family).isSome

def traceSummaryFor (n : Nat) : String :=
  match traceRun table (opsWithSecondGap n) cert.family with
  | none => s!"n={n}: traceRun = none"
  | some out =>
      s!"n={n}: a={out.a} (expected {cert.a}); b={out.b} (expected {cert.b}); z_ok={decide (out.z.norm = (cert.family.grow cert.increment).norm)}"

#eval ((stateAfter 381 cert.ops cert.family).map (fun z => (z.l,z.r)))
#eval (List.range 21).filter (fun i => secondRightPasses (280+i))
#eval (List.range 21).filter (fun i => wholeTracePasses (280+i))
#eval traceSummaryFor 289
#eval traceSummaryFor 290
#eval traceSummaryFor 291


def patchRightRpAt (index : Nat) (ops : List Action) : List Action :=
  let opsBefore := ops.take index
  match ops.drop index with
  | .right lp rp I O L R k :: rest =>
      opsBefore ++ [.right lp (rp ++ [true,false,false]) I O L R k] ++ rest
  | _ => ops

def opsWithBothRightRp : List Action :=
  patchRightRpAt 753 (patchRightRpAt 381 cert.ops)

def leftChecks (op : Action) (z : PZ) : String :=
  match op with
  | .left lp rp I O L R k =>
      let c1 := decide (z.l = .periodic lp I L)
      let c2 := decide (z.r = R.push rp)
      let c3 := decide (knownRun table k ⟨z.q,lp++I,rp⟩ = some ⟨z.q,lp,rp++O⟩)
      s!"c1={c1}; c2={c2}; c3={c3}; k={k}; actual={stateSummary z}; expectedL={wordSummary (.periodic lp I L)}; expectedR={wordSummary (R.push rp)}"
  | _ => "not a left action"

#eval firstBadAction 0 opsWithBothRightRp cert.family
#eval traceSummaryForOps opsWithBothRightRp
#eval check table { cert with ops := opsWithBothRightRp }
#eval (actionAt 846 opsWithBothRightRp)
#eval ((stateAfter 846 opsWithBothRightRp cert.family).map stateSummary)
#eval (match (stateAfter 846 opsWithBothRightRp cert.family), (actionAt 846 opsWithBothRightRp) with
       | some z, some op => leftChecks op z
       | _, _ => "state/action unavailable")

end BB6.Agent32Raw30Pump846Debug
