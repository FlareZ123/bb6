import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREOneLER0Low3
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto

def w (s : String) : List Bool := s.toList.map (· == '1')

theorem stepBlock (p : PartialMachine) (k : Nat) (z z' : PZ)
    (h : traceRun p (List.replicate k Action.step) z = some ⟨z',0,k⟩) (n : Nat) :
    run0 p k (z.eval n) = some (z'.eval n) := by
  simpa only [Nat.zero_mul,Nat.zero_add] using traceRun_sound p (List.replicate k Action.step) h n

theorem sweepBlock (p : PartialMachine) (op : Action) (k : Nat) (z z' : PZ)
    (h : action p op z = some ⟨z',k,0⟩) (n : Nat) :
    run0 p (k*n) (z.eval n) = some (z'.eval n) := by
  simpa only [Nat.add_zero] using action_sound p op h n

theorem reframe (p : PartialMachine) (z z' : PZ) (h : z.norm = z'.norm) (n : Nat) :
    run0 p 0 (z.eval n) = some (z'.eval n) := by
  have H := congrArg (fun x : PZ => x.eval n) h
  rw [PZ.norm_sound,PZ.norm_sound] at H
  exact congrArg some H

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none
def start : PZ := (⟨4,(.periodic [false,true,true,true,false,true,true,true,true,true,true,true,true] [true] (.lit [])),(.lit [])⟩ : PZ)
def finish : PZ := (⟨4,(.periodic [true,true,true,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [])⟩ : PZ)
theorem h0 (n : Nat) : run0 table 19 ( (⟨4,(.periodic [false,true,true,true,false,true,true,true,true,true,true,true,true] [true] (.lit [])),(.lit [])⟩ : PZ).eval n) = some ( (⟨0,(.periodic [] [true] (.lit [])),(.lit [true,true,true,true,true,true,true,true,false,true,true,true,true])⟩ : PZ).eval n) :=
  stepBlock table 19 (⟨4,(.periodic [false,true,true,true,false,true,true,true,true,true,true,true,true] [true] (.lit [])),(.lit [])⟩ : PZ) (⟨0,(.periodic [] [true] (.lit [])),(.lit [true,true,true,true,true,true,true,true,false,true,true,true,true])⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table (1*n) ( (⟨0,(.periodic [] [true] (.lit [])),(.lit [true,true,true,true,true,true,true,true,false,true,true,true,true])⟩ : PZ).eval n) = some ( (⟨0,(.lit []),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,true,false,true,true,true,true]))⟩ : PZ).eval n) :=
  sweepBlock table (.left [] [] [true] [true] (.lit []) (.lit [true,true,true,true,true,true,true,true,false,true,true,true,true]) 1) 1 (⟨0,(.periodic [] [true] (.lit [])),(.lit [true,true,true,true,true,true,true,true,false,true,true,true,true])⟩ : PZ) (⟨0,(.lit []),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,true,false,true,true,true,true]))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table 0 ( (⟨0,(.lit []),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,true,false,true,true,true,true]))⟩ : PZ).eval n) = some ( (⟨0,(.lit []),(.periodic [true,true,true,true,true,true,true,true] [true] (.lit [false,true,true,true,true]))⟩ : PZ).eval n) :=
  reframe table (⟨0,(.lit []),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,true,false,true,true,true,true]))⟩ : PZ) (⟨0,(.lit []),(.periodic [true,true,true,true,true,true,true,true] [true] (.lit [false,true,true,true,true]))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 26 ( (⟨0,(.lit []),(.periodic [true,true,true,true,true,true,true,true] [true] (.lit [false,true,true,true,true]))⟩ : PZ).eval n) = some ( (⟨2,(.lit [false,true,true,true,true,true,false,true,true]),(.periodic [] [true] (.lit [false,true,true,true,true]))⟩ : PZ).eval n) :=
  stepBlock table 26 (⟨0,(.lit []),(.periodic [true,true,true,true,true,true,true,true] [true] (.lit [false,true,true,true,true]))⟩ : PZ) (⟨2,(.lit [false,true,true,true,true,true,false,true,true]),(.periodic [] [true] (.lit [false,true,true,true,true]))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table (3*n) ( (⟨2,(.lit [false,true,true,true,true,true,false,true,true]),(.periodic [] [true] (.lit [false,true,true,true,true]))⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,true,false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ).eval n) :=
  sweepBlock table (.right [false] [] [true] [true] (.lit [true,true,true,true,true,false,true,true]) (.lit [false,true,true,true,true]) 3) 3 (⟨2,(.lit [false,true,true,true,true,true,false,true,true]),(.periodic [] [true] (.lit [false,true,true,true,true]))⟩ : PZ) (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,true,false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 0 ( (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,true,false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false,true,true,true,true,true] [true] (.lit [false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,true,false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ) (⟨2,(.periodic [false,true,true,true,true,true] [true] (.lit [false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 12 ( (⟨2,(.periodic [false,true,true,true,true,true] [true] (.lit [false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ).eval n) = some ( (⟨0,(.periodic [] [true] (.lit [false,true,true])),(.lit [true,true,true,true,true,true,true,false,true,true,true])⟩ : PZ).eval n) :=
  stepBlock table 12 (⟨2,(.periodic [false,true,true,true,true,true] [true] (.lit [false,true,true])),(.lit [false,true,true,true,true])⟩ : PZ) (⟨0,(.periodic [] [true] (.lit [false,true,true])),(.lit [true,true,true,true,true,true,true,false,true,true,true])⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table (1*n) ( (⟨0,(.periodic [] [true] (.lit [false,true,true])),(.lit [true,true,true,true,true,true,true,false,true,true,true])⟩ : PZ).eval n) = some ( (⟨0,(.lit [false,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,false,true,true,true]))⟩ : PZ).eval n) :=
  sweepBlock table (.left [] [] [true] [true] (.lit [false,true,true]) (.lit [true,true,true,true,true,true,true,false,true,true,true]) 1) 1 (⟨0,(.periodic [] [true] (.lit [false,true,true])),(.lit [true,true,true,true,true,true,true,false,true,true,true])⟩ : PZ) (⟨0,(.lit [false,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,false,true,true,true]))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨0,(.lit [false,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,false,true,true,true]))⟩ : PZ).eval n) = some ( (⟨0,(.lit [false,true,true]),(.periodic [true,true,true,true,true,true,true] [true] (.lit [false,true,true,true]))⟩ : PZ).eval n) :=
  reframe table (⟨0,(.lit [false,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,true,false,true,true,true]))⟩ : PZ) (⟨0,(.lit [false,true,true]),(.periodic [true,true,true,true,true,true,true] [true] (.lit [false,true,true,true]))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 23 ( (⟨0,(.lit [false,true,true]),(.periodic [true,true,true,true,true,true,true] [true] (.lit [false,true,true,true]))⟩ : PZ).eval n) = some ( (⟨2,(.lit [false,true,true,true,true,false,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true,true]))⟩ : PZ).eval n) :=
  stepBlock table 23 (⟨0,(.lit [false,true,true]),(.periodic [true,true,true,true,true,true,true] [true] (.lit [false,true,true,true]))⟩ : PZ) (⟨2,(.lit [false,true,true,true,true,false,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true,true]))⟩ : PZ) (by decide) n
theorem h10 (n : Nat) : run0 table (3*n) ( (⟨2,(.lit [false,true,true,true,true,false,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true,true]))⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ).eval n) :=
  sweepBlock table (.right [false] [] [true] [true] (.lit [true,true,true,true,false,true,true,true,true]) (.lit [false,true,true,true]) 3) 3 (⟨2,(.lit [false,true,true,true,true,false,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true,true]))⟩ : PZ) (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ) (by decide) n
theorem h11 (n : Nat) : run0 table 0 ( (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false,true,true,true,true] [true] (.lit [false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic [false] [true] (.lit [true,true,true,true,false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ) (⟨2,(.periodic [false,true,true,true,true] [true] (.lit [false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ) (by decide) n
theorem h12 (n : Nat) : run0 table 11 ( (⟨2,(.periodic [false,true,true,true,true] [true] (.lit [false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ).eval n) = some ( (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true])),(.lit [true,true,true,true,true,true,false,true,true])⟩ : PZ).eval n) :=
  stepBlock table 11 (⟨2,(.periodic [false,true,true,true,true] [true] (.lit [false,true,true,true,true])),(.lit [false,true,true,true])⟩ : PZ) (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true])),(.lit [true,true,true,true,true,true,false,true,true])⟩ : PZ) (by decide) n
theorem h13 (n : Nat) : run0 table (1*n) ( (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true])),(.lit [true,true,true,true,true,true,false,true,true])⟩ : PZ).eval n) = some ( (⟨0,(.lit [false,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,false,true,true]))⟩ : PZ).eval n) :=
  sweepBlock table (.left [] [] [true] [true] (.lit [false,true,true,true,true]) (.lit [true,true,true,true,true,true,false,true,true]) 1) 1 (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true])),(.lit [true,true,true,true,true,true,false,true,true])⟩ : PZ) (⟨0,(.lit [false,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,false,true,true]))⟩ : PZ) (by decide) n
theorem h14 (n : Nat) : run0 table 0 ( (⟨0,(.lit [false,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,false,true,true]))⟩ : PZ).eval n) = some ( (⟨0,(.lit [false,true,true,true,true]),(.periodic [true,true,true,true,true,true] [true] (.lit [false,true,true]))⟩ : PZ).eval n) :=
  reframe table (⟨0,(.lit [false,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,true,false,true,true]))⟩ : PZ) (⟨0,(.lit [false,true,true,true,true]),(.periodic [true,true,true,true,true,true] [true] (.lit [false,true,true]))⟩ : PZ) (by decide) n
theorem h15 (n : Nat) : run0 table 20 ( (⟨0,(.lit [false,true,true,true,true]),(.periodic [true,true,true,true,true,true] [true] (.lit [false,true,true]))⟩ : PZ).eval n) = some ( (⟨2,(.lit [false,true,true,true,false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true]))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨0,(.lit [false,true,true,true,true]),(.periodic [true,true,true,true,true,true] [true] (.lit [false,true,true]))⟩ : PZ) (⟨2,(.lit [false,true,true,true,false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true]))⟩ : PZ) (by decide) n
theorem h16 (n : Nat) : run0 table (3*n) ( (⟨2,(.lit [false,true,true,true,false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true]))⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false] [true] (.lit [true,true,true,false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ).eval n) :=
  sweepBlock table (.right [false] [] [true] [true] (.lit [true,true,true,false,true,true,true,true,true,true]) (.lit [false,true,true]) 3) 3 (⟨2,(.lit [false,true,true,true,false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true,true]))⟩ : PZ) (⟨2,(.periodic [false] [true] (.lit [true,true,true,false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ) (by decide) n
theorem h17 (n : Nat) : run0 table 0 ( (⟨2,(.periodic [false] [true] (.lit [true,true,true,false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false,true,true,true] [true] (.lit [false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic [false] [true] (.lit [true,true,true,false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ) (⟨2,(.periodic [false,true,true,true] [true] (.lit [false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ) (by decide) n
theorem h18 (n : Nat) : run0 table 10 ( (⟨2,(.periodic [false,true,true,true] [true] (.lit [false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ).eval n) = some ( (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true,true,true])),(.lit [true,true,true,true,true,false,true])⟩ : PZ).eval n) :=
  stepBlock table 10 (⟨2,(.periodic [false,true,true,true] [true] (.lit [false,true,true,true,true,true,true])),(.lit [false,true,true])⟩ : PZ) (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true,true,true])),(.lit [true,true,true,true,true,false,true])⟩ : PZ) (by decide) n
theorem h19 (n : Nat) : run0 table (1*n) ( (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true,true,true])),(.lit [true,true,true,true,true,false,true])⟩ : PZ).eval n) = some ( (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,false,true]))⟩ : PZ).eval n) :=
  sweepBlock table (.left [] [] [true] [true] (.lit [false,true,true,true,true,true,true]) (.lit [true,true,true,true,true,false,true]) 1) 1 (⟨0,(.periodic [] [true] (.lit [false,true,true,true,true,true,true])),(.lit [true,true,true,true,true,false,true])⟩ : PZ) (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,false,true]))⟩ : PZ) (by decide) n
theorem h20 (n : Nat) : run0 table 0 ( (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,false,true]))⟩ : PZ).eval n) = some ( (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [true,true,true,true,true] [true] (.lit [false,true]))⟩ : PZ).eval n) :=
  reframe table (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [] [true] (.lit [true,true,true,true,true,false,true]))⟩ : PZ) (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [true,true,true,true,true] [true] (.lit [false,true]))⟩ : PZ) (by decide) n
theorem h21 (n : Nat) : run0 table 17 ( (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [true,true,true,true,true] [true] (.lit [false,true]))⟩ : PZ).eval n) = some ( (⟨2,(.lit [false,true,true,false,true,true,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true]))⟩ : PZ).eval n) :=
  stepBlock table 17 (⟨0,(.lit [false,true,true,true,true,true,true]),(.periodic [true,true,true,true,true] [true] (.lit [false,true]))⟩ : PZ) (⟨2,(.lit [false,true,true,false,true,true,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true]))⟩ : PZ) (by decide) n
theorem h22 (n : Nat) : run0 table (3*n) ( (⟨2,(.lit [false,true,true,false,true,true,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true]))⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false] [true] (.lit [true,true,false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ).eval n) :=
  sweepBlock table (.right [false] [] [true] [true] (.lit [true,true,false,true,true,true,true,true,true,true,true]) (.lit [false,true]) 3) 3 (⟨2,(.lit [false,true,true,false,true,true,true,true,true,true,true,true]),(.periodic [] [true] (.lit [false,true]))⟩ : PZ) (⟨2,(.periodic [false] [true] (.lit [true,true,false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ) (by decide) n
theorem h23 (n : Nat) : run0 table 0 ( (⟨2,(.periodic [false] [true] (.lit [true,true,false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ).eval n) = some ( (⟨2,(.periodic [false,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic [false] [true] (.lit [true,true,false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ) (⟨2,(.periodic [false,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ) (by decide) n
theorem h24 (n : Nat) : run0 table 4 ( (⟨2,(.periodic [false,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ).eval n) = some ( (⟨4,(.periodic [true,true,true,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [])⟩ : PZ).eval n) :=
  stepBlock table 4 (⟨2,(.periodic [false,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [false,true])⟩ : PZ) (⟨4,(.periodic [true,true,true,true,true] [true] (.lit [false,true,true,true,true,true,true,true,true])),(.lit [])⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (16*n+142) (start.eval n) = some (finish.eval n) := by
  rw [show 16*n+142=19+1*n+0+26+3*n+0+12+1*n+0+23+3*n+0+11+1*n+0+20+3*n+0+10+1*n+0+17+3*n+0+4 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n)) (h10 n)) (h11 n)) (h12 n)) (h13 n)) (h14 n)) (h15 n)) (h16 n)) (h17 n)) (h18 n)) (h19 n)) (h20 n)) (h21 n)) (h22 n)) (h23 n)) (h24 n))
#print axioms advance
end BB6.Agent32Raw30OneREOneLER0Low3
