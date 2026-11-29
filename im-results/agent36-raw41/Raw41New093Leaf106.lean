import Agent46AutoPump

namespace BB6.Agent36Raw41Child093Leaf106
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
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,2⟩)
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

def f0 : PZ := ⟨2, (lit "011"), (periodic "101100011" "00011" (lit "00111"))⟩
def f1 : PZ := ⟨2, (lit "011"), (periodic "10110001100011" "00011" (lit "0011"))⟩
def f2 : PZ := ⟨2, (lit "011"), (periodic "1011000110001100011" "00011" (lit "001"))⟩
def f3 : PZ := ⟨2, (lit "011"), (periodic "101100011000110001100011" "00011" (lit "00"))⟩
def f4 : PZ := ⟨2, (lit "011"), (periodic "10110001100011000110001100011" "00011" (lit "011"))⟩
def f5 : PZ := ⟨2, (lit "011"), (periodic "1011000110001100011000110001100011" "00011" (lit "00111"))⟩

def ops0 : List Action := List.replicate 68 Action.step ++ [Action.right (bits "0") (bits "011") (bits "00011") (bits "11011") (lit "1101111011") (lit "00111") 9] ++ List.replicate 10 Action.step ++ [Action.left (bits "1111011") (bits "") (bits "11011") (bits "01100") (lit "1101111011") (lit "11") 19] ++ List.replicate 74 Action.step

theorem phase0 (n : Nat) : run0 table (28*n+152) (f0.eval n) = some (f1.eval n) :=
  phaseSound f0 f1 ops0 28 152 (by decide) n

def ops1 : List Action := List.replicate 68 Action.step ++ [Action.right (bits "0") (bits "01100011") (bits "00011") (bits "11011") (lit "1101111011") (lit "0011") 9] ++ List.replicate 19 Action.step ++ [Action.left (bits "111101111011") (bits "") (bits "11011") (bits "01100") (lit "1101111011") (lit "1") 19] ++ List.replicate 93 Action.step

theorem phase1 (n : Nat) : run0 table (28*n+180) (f1.eval n) = some (f2.eval n) :=
  phaseSound f1 f2 ops1 28 180 (by decide) n

def ops2 : List Action := List.replicate 68 Action.step ++ [Action.right (bits "0") (bits "0110001100011") (bits "00011") (bits "11011") (lit "1101111011") (lit "001") 9] ++ List.replicate 28 Action.step ++ [Action.left (bits "11110111101111011") (bits "") (bits "11011") (bits "01100") (lit "1101111011") (lit "") 19] ++ List.replicate 112 Action.step

theorem phase2 (n : Nat) : run0 table (28*n+208) (f2.eval n) = some (f3.eval n) :=
  phaseSound f2 f3 ops2 28 208 (by decide) n

def ops3 : List Action := List.replicate 68 Action.step ++ [Action.right (bits "0") (bits "011000110001100011") (bits "00011") (bits "11011") (lit "1101111011") (lit "00") 9] ++ List.replicate 42 Action.step ++ [Action.left (bits "111011110111101111011") (bits "") (bits "11011") (bits "00110") (lit "1101111011") (lit "11") 19] ++ List.replicate 128 Action.step

theorem phase3 (n : Nat) : run0 table (28*n+238) (f3.eval n) = some (f4.eval n) :=
  phaseSound f3 f4 ops3 28 238 (by decide) n

def ops4 : List Action := List.replicate 68 Action.step ++ [Action.right (bits "0") (bits "01100011000110001100011") (bits "00011") (bits "11011") (lit "1101111011") (lit "011") 9] ++ List.replicate 54 Action.step ++ [Action.left (bits "111101111011110111101111011") (bits "") (bits "11011") (bits "01100") (lit "1101111011") (lit "111") 19] ++ List.replicate 150 Action.step

theorem phase4 (n : Nat) : run0 table (28*n+272) (f4.eval n) = some (f5.eval n) :=
  phaseSound f4 f5 ops4 28 272 (by decide) n

theorem shift (n : Nat) : f5.eval n = f0.eval (5+n) := by
  have h : f5 = f0.grow 5 := by decide
  rw [h,PZ.grow_sound]

theorem cycle (n : Nat) : run0 table (140*n+1050) (f0.eval n) = some (f0.eval (5+n)) := by
  have h0 := phase0 n
  have h1 := join0 h0 (phase1 n)
  have h2 := join0 h1 (phase2 n)
  have h3 := join0 h2 (phase3 n)
  have h4 := join0 h3 (phase4 n)
  simpa only [show (28*n+152)+(28*n+180)+(28*n+208)+(28*n+238)+(28*n+272) = 140*n+1050 by omega,shift] using h4

def family (n : Nat) : Z0 := f0.eval (5*n)
def cost (n : Nat) : Nat := 700*n+1050

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := cycle (5*n)
  simpa only [cost,family,show 140*(5*n)+1050 = 700*n+1050 by omega,show 5+5*n=5*(n+1) by omega] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 158 cost _ _ growth m hm
  · rfl
  · intro n; unfold cost; omega
#print axioms phaseSound
#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child093Leaf106
