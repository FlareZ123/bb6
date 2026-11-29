import Agent46AutoPump

namespace BB6.Agent36Raw41Child093Leaf100
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,2⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

def bits (s : String) : List Bool := s.toList.map (· == '1')
def lit (s : String) : Word := .lit (bits s)
def periodic (p b : String) (s : Word) : Word := .periodic (bits p) (bits b) s

/-- A finite symbolic trace can end at a different family; unlike single-phase
    growth checking, this admits a cycle of arbitrarily many boundary phases. -/
def phaseCheck (s t : PZ) (ops : List Action) (a b : Nat) : Bool :=
  match traceRun table ops s with
  | none => false
  | some out => decide (out.a = a ∧ out.b = b ∧ out.z.norm = t.norm)

theorem phaseSound (s t : PZ) (ops : List Action) (a b : Nat)
    (h : phaseCheck s t ops a b = true) (n : Nat) :
    run0 table (a*n+b) (s.eval n) = some (t.eval n) := by
  unfold phaseCheck at h
  cases hr : traceRun table ops s with
  | none => simp [hr] at h
  | some out =>
    simp only [hr,decide_eq_true_eq] at h
    have hs := traceRun_sound table ops hr n
    have hn := congrArg (fun z : PZ => z.eval n) h.2.2
    rw [PZ.norm_sound,PZ.norm_sound] at hn
    rw [h.1,h.2.1,hn] at hs
    exact hs

def f0 : PZ := ⟨2, (lit "011"), (periodic "1011" "0011" (lit "000110011011"))⟩
def f1 : PZ := ⟨2, (lit "011"), (periodic "10110011" "0011" (lit "0010011011"))⟩
def f2 : PZ := ⟨2, (lit "011"), (periodic "101100110011" "0011" (lit "00011011"))⟩
def f3 : PZ := ⟨2, (lit "011"), (periodic "1011001100110011" "0011" (lit "001011"))⟩
def f4 : PZ := ⟨2, (lit "011"), (periodic "101100110011001100110011" "0011" (lit ""))⟩
def f5 : PZ := ⟨2, (lit "011"), (periodic "1011001100110011001100110011" "0011" (lit "011"))⟩
def f6 : PZ := ⟨2, (lit "011"), (periodic "1011001100110011001100110011" "0011" (lit "000011011"))⟩
def f7 : PZ := ⟨2, (lit "011"), (periodic "10110011001100110011001100110011" "0011" (lit "000110011011"))⟩

def ops0 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "11") (bits "0011") (bits "1011") (lit "1011") (lit "000110011011") 4] ++ List.replicate 6 Action.step ++ [Action.left (bits "1111011") (bits "") (bits "1011") (bits "1100") (lit "1011") (lit "10011011") 16] ++ List.replicate 52 Action.step

theorem phase0 (n : Nat) : run0 table (20*n+60) (f0.eval n) = some (f1.eval n) :=
  phaseSound f0 f1 ops0 20 60 (by decide) n

def ops1 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "110011") (bits "0011") (bits "1011") (lit "1011") (lit "0010011011") 4] ++ List.replicate 9 Action.step ++ [Action.left (bits "1110111011") (bits "0") (bits "1011") (bits "1100") (lit "1011") (lit "011011") 16] ++ List.replicate 67 Action.step

theorem phase1 (n : Nat) : run0 table (20*n+78) (f1.eval n) = some (f2.eval n) :=
  phaseSound f1 f2 ops1 20 78 (by decide) n

def ops2 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "1100110011") (bits "0011") (bits "1011") (lit "1011") (lit "00011011") 4] ++ List.replicate 14 Action.step ++ [Action.left (bits "111101110111011") (bits "") (bits "1011") (bits "1100") (lit "1011") (lit "1011") 16] ++ List.replicate 84 Action.step

theorem phase2 (n : Nat) : run0 table (20*n+100) (f2.eval n) = some (f3.eval n) :=
  phaseSound f2 f3 ops2 20 100 (by decide) n

def ops3 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "11001100110011") (bits "0011") (bits "1011") (lit "1011") (lit "001011") 4] ++ List.replicate 17 Action.step ++ [Action.left (bits "111011101110111011") (bits "0") (bits "1011") (bits "1100") (lit "1011") (lit "11") 16] ++ List.replicate 99 Action.step

theorem phase3 (n : Nat) : run0 table (20*n+118) (f3.eval n) = some (f4.eval n) :=
  phaseSound f3 f4 ops3 20 118 (by decide) n

def ops4 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "1100110011001100110011") (bits "0011") (bits "1011") (lit "1011") (lit "") 4] ++ List.replicate 31 Action.step ++ [Action.left (bits "11101110111011101110111011") (bits "") (bits "1011") (bits "0110") (lit "1011") (lit "11") 16] ++ List.replicate 129 Action.step

theorem phase4 (n : Nat) : run0 table (20*n+162) (f4.eval n) = some (f5.eval n) :=
  phaseSound f4 f5 ops4 20 162 (by decide) n

def ops5 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "11001100110011001100110011") (bits "0011") (bits "1011") (lit "1011") (lit "011") 4] ++ List.replicate 64 Action.step ++ [Action.left (bits "111101110111011101110111011") (bits "") (bits "1011") (bits "1100") (lit "1011") (lit "0011011") 16] ++ List.replicate 132 Action.step

theorem phase5 (n : Nat) : run0 table (20*n+198) (f5.eval n) = some (f6.eval n) :=
  phaseSound f5 f6 ops5 20 198 (by decide) n

def ops6 : List Action := List.replicate 2 Action.step ++ [Action.right (bits "0") (bits "11001100110011001100110011") (bits "0011") (bits "1011") (lit "1011") (lit "000011011") 4] ++ List.replicate 80 Action.step ++ [Action.left (bits "1111011101110111011101110111011") (bits "") (bits "1011") (bits "1100") (lit "1011") (lit "0110011011") 16] ++ List.replicate 148 Action.step

theorem phase6 (n : Nat) : run0 table (20*n+230) (f6.eval n) = some (f7.eval n) :=
  phaseSound f6 f7 ops6 20 230 (by decide) n

theorem shift (n : Nat) : f7.eval n = f0.eval (7+n) := by
  have h : f7 = f0.grow 7 := by decide
  rw [h,PZ.grow_sound]

theorem cycle (n : Nat) : run0 table (140*n+946) (f0.eval n) = some (f0.eval (7+n)) := by
  have h0 := phase0 n
  have h1 := join0 h0 (phase1 n)
  have h2 := join0 h1 (phase2 n)
  have h3 := join0 h2 (phase3 n)
  have h4 := join0 h3 (phase4 n)
  have h5 := join0 h4 (phase5 n)
  have h6 := join0 h5 (phase6 n)
  simpa only [show (20*n+60)+(20*n+78)+(20*n+100)+(20*n+118)+(20*n+162)+(20*n+198)+(20*n+230) = 140*n+946 by omega,shift] using h6

def family (n : Nat) : Z0 := f0.eval (7*n)
def cost (n : Nat) : Nat := 980*n+946

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := cycle (7*n)
  simpa only [cost,family,show 140*(7*n)+946 = 980*n+946 by omega,show 7+7*n=7*(n+1) by omega] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 172 cost _ _ growth m hm
  · rfl
  · intro n; unfold cost; omega
#print axioms phaseSound
#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child093Leaf100
