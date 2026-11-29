import Agent46AutoPump
namespace BB6.Agent36Raw41Child093Leaf101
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
  | 5,false => some (some ⟨true,true,3⟩)
  | _,_ => none

def bits (s : String) : List Bool := s.toList.map (· == '1')
def lit (s : String) : Word := .lit (bits s)
def periodic (p b : String) (s : Word) : Word := .periodic (bits p) (bits b) s
def tail (p : String) : Word := periodic p "00" (lit "11011")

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

def f0 : PZ := ⟨2, (lit "011"), (periodic "101100011000110001100011" "0001100011" (tail "0110011000"))⟩
def f1 : PZ := ⟨2, (lit "011"), (periodic "101100011000110001100011" "0001100011" (tail "001110011000"))⟩
def f2 : PZ := ⟨2, (lit "011"), (periodic "101100011000110001100011" "0001100011" (tail "00000011001000"))⟩
def f3 : PZ := ⟨2, (lit "011"), (periodic "10110001100011000110001100011" "0001100011" (tail "01111001000"))⟩
def f4 : PZ := ⟨2, (lit "011"), (periodic "10110001100011000110001100011" "0001100011" (tail "0011111001000"))⟩
def f5 : PZ := ⟨2, (lit "011"), (periodic "10110001100011000110001100011" "0001100011" (tail "000000001100000"))⟩
def f6 : PZ := ⟨2, (lit "011"), (periodic "1011000110001100011000110001100011" "0001100011" (tail "011001100000"))⟩

def ops0 : List Action := [Action.right (bits "0") (bits "101100011000110001100011") (bits "0001100011") (bits "1111011110") (lit "11") (tail "0110011000") 22] ++ List.replicate 62 Action.step ++ [Action.left (bits "1111011110111101111011110") (bits "") (bits "1111011110") (bits "0110001100") (lit "11") (tail "1110011000") 38] ++ List.replicate 112 Action.step

theorem phase0 (n : Nat) : run0 table (60*n+174) (f0.eval n) = some (f1.eval n) :=
  phaseSound f0 f1 ops0 60 174 (by decide) n

def ops1 : List Action := [Action.right (bits "0") (bits "101100011000110001100011") (bits "0001100011") (bits "1111011110") (lit "11") (tail "001110011000") 22] ++ List.replicate 99 Action.step ++ [Action.left (bits "11111011110111101111011110") (bits "") (bits "1111011110") (bits "1100011000") (lit "11") (tail "00011001000") 38] ++ List.replicate 115 Action.step

theorem phase1 (n : Nat) : run0 table (60*n+214) (f1.eval n) = some (f2.eval n) :=
  phaseSound f1 f2 ops1 60 214 (by decide) n

def ops2 : List Action := [Action.right (bits "0") (bits "101100011000110001100011") (bits "0001100011") (bits "1111011110") (lit "11") (tail "00000011001000") 22] ++ List.replicate 64 Action.step ++ [Action.left (bits "11101111011110111101111011110") (bits "") (bits "1111011110") (bits "0011000110") (lit "11") (tail "1111001000") 38] ++ List.replicate 128 Action.step

theorem phase2 (n : Nat) : run0 table (60*n+192) (f2.eval n) = some (f3.eval n) :=
  phaseSound f2 f3 ops2 60 192 (by decide) n

def ops3 : List Action := [Action.right (bits "0") (bits "10110001100011000110001100011") (bits "0001100011") (bits "1111011110") (lit "11") (tail "01111001000") 22] ++ List.replicate 73 Action.step ++ [Action.left (bits "111101111011110111101111011110") (bits "") (bits "1111011110") (bits "0110001100") (lit "11") (tail "11111001000") 38] ++ List.replicate 131 Action.step

theorem phase3 (n : Nat) : run0 table (60*n+204) (f3.eval n) = some (f4.eval n) :=
  phaseSound f3 f4 ops3 60 204 (by decide) n

def ops4 : List Action := [Action.right (bits "0") (bits "10110001100011000110001100011") (bits "0001100011") (bits "1111011110") (lit "11") (tail "0011111001000") 22] ++ List.replicate 126 Action.step ++ [Action.left (bits "1111101111011110111101111011110") (bits "") (bits "1111011110") (bits "1100011000") (lit "11") (tail "000001100000") 38] ++ List.replicate 134 Action.step

theorem phase4 (n : Nat) : run0 table (60*n+260) (f4.eval n) = some (f5.eval n) :=
  phaseSound f4 f5 ops4 60 260 (by decide) n

def ops5 : List Action := [Action.right (bits "0") (bits "10110001100011000110001100011") (bits "0001100011") (bits "1111011110") (lit "11") (tail "000000001100000") 22] ++ List.replicate 75 Action.step ++ [Action.left (bits "1110111101111011110111101111011110") (bits "") (bits "1111011110") (bits "0011000110") (lit "11") (tail "11001100000") 38] ++ List.replicate 147 Action.step

theorem phase5 (n : Nat) : run0 table (60*n+222) (f5.eval n) = some (f6.eval n) :=
  phaseSound f5 f6 ops5 60 222 (by decide) n

theorem shift (n : Nat) : f6.eval n = f0.eval (1+n) := by
  have h : f6 = f0.grow 1 := by decide
  rw [h,PZ.grow_sound]

theorem cycle (n : Nat) : run0 table (360*n+1266) (f0.eval n) = some (f0.eval (1+n)) := by
  have h0 := phase0 n
  have h1 := join0 h0 (phase1 n)
  have h2 := join0 h1 (phase2 n)
  have h3 := join0 h2 (phase3 n)
  have h4 := join0 h3 (phase4 n)
  have h5 := join0 h4 (phase5 n)
  simpa only [show (60*n+174)+(60*n+214)+(60*n+192)+(60*n+204)+(60*n+260)+(60*n+222) = 360*n+1266 by omega,shift] using h5

def family (n : Nat) : Z0 := f0.eval (1*n)
def cost (n : Nat) := 360*n+1266
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := cycle (1*n)
  simpa only [cost,family,show 360*(1*n)+1266 = 360*n+1266 by omega,show 1+1*n=1*(n+1) by omega] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 1122 cost _ _ growth m hm
  · rfl
  · intro n; unfold cost; omega
#print axioms phaseSound
#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child093Leaf101
