import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREOneLER2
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
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none
namespace Phase0
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "100100101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100100101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100100101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010100101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001001010100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010100101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase0

namespace Phase1
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "10100101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10100101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10100101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ).eval n) = some ( (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ) (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 2 ( (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101"))⟩ : PZ).eval n) :=
  stepBlock table 2 (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001010100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+96) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+96=0+13+12*n+0+80+2+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase1

namespace Phase2
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "10100101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100100101100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase2

namespace Phase3
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "1100101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101"))⟩ : PZ) (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 14 ( (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001"))⟩ : PZ).eval n) :=
  stepBlock table 14 (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100101001001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+108) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+108=0+13+12*n+0+80+14+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase3

namespace Phase4
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "1001001001")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010010101001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase4

namespace Phase5
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "101001001")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100100101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001"))⟩ : PZ) (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 14 ( (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100100101"))⟩ : PZ).eval n) :=
  stepBlock table 14 (⟨1,(.periodic  (w "11011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100100101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001010100100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+108) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+108=0+13+12*n+0+80+14+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase5

namespace Phase6
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "10100100101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100100101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100100101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100100101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100100101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100100101100100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100100101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase6

namespace Phase7
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100101101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "1100100101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100100101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100100101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100100101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100100101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100101101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100100101"))⟩ : PZ) (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100101101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 10 ( (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100101101"))⟩ : PZ).eval n) :=
  stepBlock table 10 (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "010100101101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100101101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100101101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010100101101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100101101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100101101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100101101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100101101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100101101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+104) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+104=0+13+12*n+0+80+10+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase7

namespace Phase8
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100101101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "010101101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100101101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "100101101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "100101101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100101101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100101101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "100101101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010101101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010101101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010101101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010101101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001001010101101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001010101101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010101101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010101101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001010101101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "010101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "010101101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase8

namespace Phase9
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "010101101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "010101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "010101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10101101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "10101101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10101101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10101101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "10101101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010101001001"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101101"))⟩ : PZ) (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010101001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 20 ( (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010101001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001001"))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010101001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001001"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001010101001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+114) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+114=0+13+12*n+0+80+20+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase9

namespace Phase10
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01101001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "10101001001")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001001")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001001"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001001"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001001"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001001"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100100101101001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001001")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01101001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase10

namespace Phase11
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01101001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01101001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01101001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "1101001001")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001001")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001001"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001001"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001001"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001001"))⟩ : PZ).eval n) = some ( (⟨4,(.periodic  (w "1011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101001001001001"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001001"))⟩ : PZ) (⟨4,(.periodic  (w "1011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101001001001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 6 ( (⟨4,(.periodic  (w "1011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001001"))⟩ : PZ).eval n) :=
  stepBlock table 6 (⟨4,(.periodic  (w "1011")  (w "011011") (.lit  (w ""))),(.lit  (w "100101001001001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001001"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100101001001001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+100) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+100=0+13+12*n+0+80+6+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase11

namespace Phase12
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "1001001001001")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001001001")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001001"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001001"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001001001"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001001"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010010101001001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001001")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase12

namespace Phase13
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001001001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "101001001001")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001001"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001001001"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001"))⟩ : PZ).eval n) = some ( (⟨4,(.periodic  (w "01111011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001001001001"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001"))⟩ : PZ) (⟨4,(.periodic  (w "01111011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001001001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 18 ( (⟨4,(.periodic  (w "01111011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001001001001"))⟩ : PZ).eval n) :=
  stepBlock table 18 (⟨4,(.periodic  (w "01111011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001001001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001001001001"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001001001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010101001001001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001001001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001001001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001001001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001001001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001001001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+112) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+112=0+13+12*n+0+80+18+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase13

namespace Phase14
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001001001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "011001001001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001001001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "101001001001001")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001001001001")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001001001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001001001001"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001001"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001001001001"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001001001001"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001001001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001001001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001001001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001001011001001001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001001001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001001001001")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001001001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001001001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "011001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "011001001001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase14

namespace Phase15
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "011001001001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001011001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "011001001001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "011001001001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001001001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "11001001001001")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001001001001")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001001001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001001001001"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001001001001"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001001001001"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001001001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001001001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001011001001"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001001001001"))⟩ : PZ) (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001011001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 10 ( (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001011001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001011001001"))⟩ : PZ).eval n) :=
  stepBlock table 10 (⟨5,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "0101001011001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001011001001"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001011001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001011001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100101001011001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001011001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001011001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001011001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001011001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001011001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001011001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+104) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+104=0+13+12*n+0+80+10+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase15

namespace Phase16
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001011001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101011001001")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001011001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001011001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "1001011001001")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001011001001")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001011001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001011001001"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001011001001"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001011001001"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001011001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001011001001"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101011001001"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001011001001"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101011001001"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101011001001"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101011001001")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010010101011001001")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101011001001"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101011001001")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101011001001")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101011001001")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101011001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101011001001")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase16

namespace Phase17
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101011001001")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001011")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101011001001")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101011001001")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101011001001"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "101011001001")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101011001001")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101011001001"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101011001001"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101011001001"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101011001001"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101011001001"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101011001001"))⟩ : PZ).eval n) = some ( (⟨4,(.periodic  (w "011101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001011"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101011001001"))⟩ : PZ) (⟨4,(.periodic  (w "011101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001011"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 46 ( (⟨4,(.periodic  (w "011101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001011"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001011"))⟩ : PZ).eval n) :=
  stepBlock table 46 (⟨4,(.periodic  (w "011101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01001011"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001011"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001011"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001011")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001010101001011")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010101001011"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001011")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001011")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010101001011")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001011")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001011")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+140) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+140=0+13+12*n+0+80+46+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase17

namespace Phase18
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001011")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01101001011")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010101001011")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001011"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "10101001011")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10101001011")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001011"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001011"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001011"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10101001011"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001011"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001011"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001011"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10101001011"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001011"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001011"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001011")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100100101101001011")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101101001011"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001011")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001011")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101101001011")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01101001011")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01101001011")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase18

namespace Phase19
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01101001011")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010010010100100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01101001011")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01101001011")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001011"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "1101001011")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1101001011")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001011"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001011"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001011"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1101001011"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001011"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001011"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "110110110101101101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1101001011"))⟩ : PZ) (⟨1,(.periodic  (w "110110110101101101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 62 ( (⟨1,(.periodic  (w "110110110101101101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010010010100100101"))⟩ : PZ).eval n) :=
  stepBlock table 62 (⟨1,(.periodic  (w "110110110101101101011011")  (w "011011") (.lit  (w ""))),(.lit  (w "01"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010010010100100101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010010010100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010010010100100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001010010010100100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010010010100100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010010010100100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010010010100100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010010010100100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010010010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010010010100100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+156) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+156=0+13+12*n+0+80+62+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase19

namespace Phase20
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010010010100100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01010010100100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10010010100100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "10010010100100101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10010010100100101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10010010100100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10010010100100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010010100100101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10010010100100101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010010100100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010010100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101010010100100101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10010010100100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101010010100100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101010010100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101010010100100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100100101010010100100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101010010100100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101010010100100101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101010010100100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101010010100100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01010010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01010010100100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase20

namespace Phase21
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01010010100100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001010100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01010010100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01010010100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1010010100100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "1010010100100101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1010010100100101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1010010100100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1010010100100101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1010010100100101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1010010100100101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1010010100100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1010010100100101"))⟩ : PZ).eval n) = some ( (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "0010010101001010100101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1010010100100101"))⟩ : PZ) (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "0010010101001010100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 2 ( (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "0010010101001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001010100101"))⟩ : PZ).eval n) :=
  stepBlock table 2 (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "0010010101001010100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001010100101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001010100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010101001010100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010101001010100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001010100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001010100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010101001010100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001010100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+96) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+96=0+13+12*n+0+80+2+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase21

namespace Phase22
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001010100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "011001010100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0101001010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001010100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "101001010100101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010100101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001010100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001010100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010100101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "101001010100101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001010100101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010100101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001010100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001010100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001010100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001001011001010100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001001011001010100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001010100101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001010100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001001011001010100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "011001010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "011001010100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase22

namespace Phase23
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "011001010100101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001010101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "011001010100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "011001010100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001010100101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "11001010100101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "11001010100101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001010100101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001010100101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001010100101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "11001010100101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001010100101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001010100101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001010101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "11001010100101"))⟩ : PZ) (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001010101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 20 ( (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001010101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001010101"))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.periodic  (w "011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001001010101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001010101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001010101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001010101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100101001001010101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100101001001010101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001010101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001010101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100101001001010101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001010101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001010101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+114) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+114=0+13+12*n+0+80+20+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase23

namespace Phase24
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001010101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001010101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "01001001010101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001010101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "1001001010101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1001001010101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001010101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001010101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001010101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "1001001010101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001010101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001010101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001010101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1001001010101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001010101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001010101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001010101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010010101001010101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010010101001010101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001010101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001010101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010010101001010101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001010101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "0101001010101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase24

namespace Phase25
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001010101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001010101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "0101001010101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001010101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "101001010101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "101001010101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001010101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001010101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "101001010101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010101"))⟩ : PZ).eval n) = some ( (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "101001010101"))⟩ : PZ) (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table 2 ( (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101101"))⟩ : PZ).eval n) :=
  stepBlock table 2 (⟨4,(.periodic  (w "01")  (w "011011") (.lit  (w ""))),(.lit  (w "001001010100101101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101101"))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "01001001010100101101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "01001001010100101101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "01001001010100101101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (by decide) n
theorem h9 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+96) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+96=0+13+12*n+0+80+2+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n)) (h9 n))
end Phase25

namespace Phase26
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100101101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "010100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 20 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) :=
  stepBlock table 20 (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011011")) (.lit  (w "10100101101")) 12) 12 (⟨1,(.lit  (w "01011011011")),(.periodic  (w "")  (w "010010") (.lit  (w "10100101101")))⟩ : PZ) (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101101"))⟩ : PZ).eval n) = some ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101101"))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011011"))),(.lit  (w "10100101101"))⟩ : PZ) (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 39 ( (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101101"))⟩ : PZ).eval n) :=
  stepBlock table 39 (⟨1,(.periodic  (w "01011011011")  (w "011011") (.lit  (w ""))),(.lit  (w "10100101101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "0100100100101100101101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "0100100100101100101101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "0100100100101100101101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001001")  (w "001001") (.lit  (w "01100101101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+60) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+60=0+20+12*n+0+39+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase26

namespace Phase27
def start : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100101101")))⟩ : PZ)
def finish : PZ := (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100100101")))⟩ : PZ)
theorem h0 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100101101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "001001")  (w "001001") (.lit  (w "01100101101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (by decide) n
theorem h1 (n : Nat) : run0 table 13 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) = some ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) :=
  stepBlock table 13 (⟨1,(.lit  (w "")),(.periodic  (w "0010010")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (by decide) n
theorem h2 (n : Nat) : run0 table (12*n) ( (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101101"))⟩ : PZ).eval n) :=
  sweepBlock table (.right  (w "0")  (w "")  (w "010010")  (w "101101") (.lit  (w "1011011")) (.lit  (w "1100101101")) 12) 12 (⟨2,(.lit  (w "01011011")),(.periodic  (w "")  (w "010010") (.lit  (w "1100101101")))⟩ : PZ) (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101101"))⟩ : PZ) (by decide) n
theorem h3 (n : Nat) : run0 table 0 ( (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101101"))⟩ : PZ).eval n) = some ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101101"))⟩ : PZ).eval n) :=
  reframe table (⟨2,(.periodic  (w "0")  (w "101101") (.lit  (w "1011011"))),(.lit  (w "1100101101"))⟩ : PZ) (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101101"))⟩ : PZ) (by decide) n
theorem h4 (n : Nat) : run0 table 80 ( (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101101"))⟩ : PZ).eval n) = some ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100100101"))⟩ : PZ).eval n) :=
  stepBlock table 80 (⟨2,(.periodic  (w "01011011")  (w "011011") (.lit  (w ""))),(.lit  (w "1100101101"))⟩ : PZ) (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100100101"))⟩ : PZ) (by decide) n
theorem h5 (n : Nat) : run0 table (10*n) ( (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100100101"))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100100101")))⟩ : PZ).eval n) :=
  sweepBlock table (.left  (w "")  (w "")  (w "011011")  (w "010010") (.lit  (w "")) (.lit  (w "010010010100100101")) 10) 10 (⟨5,(.periodic  (w "")  (w "011011") (.lit  (w ""))),(.lit  (w "010010010100100101"))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100100101")))⟩ : PZ) (by decide) n
theorem h6 (n : Nat) : run0 table 0 ( (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100100101")))⟩ : PZ).eval n) = some ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨5,(.lit  (w "")),(.periodic  (w "")  (w "010010") (.lit  (w "010010010100100101")))⟩ : PZ) (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (by decide) n
theorem h7 (n : Nat) : run0 table 1 ( (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) :=
  stepBlock table 1 (⟨5,(.lit  (w "")),(.periodic  (w "010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (by decide) n
theorem h8 (n : Nat) : run0 table 0 ( (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ).eval n) = some ( (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100100101")))⟩ : PZ).eval n) :=
  reframe table (⟨1,(.lit  (w "")),(.periodic  (w "0010010010")  (w "010010") (.lit  (w "100100101")))⟩ : PZ) (⟨1,(.lit  (w "")),(.periodic  (w "001001001")  (w "001001") (.lit  (w "0100100101")))⟩ : PZ) (by decide) n
theorem advance (n : Nat) : run0 table (22*n+94) (start.eval n) = some (finish.eval n) := by
  rw [show 22*n+94=0+13+12*n+0+80+10*n+0+1+0 by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0 n) (h1 n)) (h2 n)) (h3 n)) (h4 n)) (h5 n)) (h6 n)) (h7 n)) (h8 n))
end Phase27

open BB6Coverage.Agent50Zipper
theorem link0 (k : Nat) : Phase0.finish.eval (k+2) = Phase1.start.eval (k+3) := by
  simp [Phase0.finish,Phase1.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge0 (k : Nat) : run0 table (22*(k+2)+60) (Phase0.start.eval (k+2)) = some (Phase1.start.eval (k+3)) := by
  rw [← link0 k]
  exact Phase0.advance (k+2)
theorem link1 (k : Nat) : Phase1.finish.eval (k+3) = Phase2.start.eval (k+3) := by
  simp [Phase1.finish,Phase2.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge1 (k : Nat) : run0 table (22*(k+3)+96) (Phase1.start.eval (k+3)) = some (Phase2.start.eval (k+3)) := by
  rw [← link1 k]
  exact Phase1.advance (k+3)
theorem link2 (k : Nat) : Phase2.finish.eval (k+3) = Phase3.start.eval (k+4) := by
  simp [Phase2.finish,Phase3.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge2 (k : Nat) : run0 table (22*(k+3)+60) (Phase2.start.eval (k+3)) = some (Phase3.start.eval (k+4)) := by
  rw [← link2 k]
  exact Phase2.advance (k+3)
theorem link3 (k : Nat) : Phase3.finish.eval (k+4) = Phase4.start.eval (k+4) := by
  simp [Phase3.finish,Phase4.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge3 (k : Nat) : run0 table (22*(k+4)+108) (Phase3.start.eval (k+4)) = some (Phase4.start.eval (k+4)) := by
  rw [← link3 k]
  exact Phase3.advance (k+4)
theorem link4 (k : Nat) : Phase4.finish.eval (k+4) = Phase5.start.eval (k+5) := by
  simp [Phase4.finish,Phase5.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge4 (k : Nat) : run0 table (22*(k+4)+60) (Phase4.start.eval (k+4)) = some (Phase5.start.eval (k+5)) := by
  rw [← link4 k]
  exact Phase4.advance (k+4)
theorem link5 (k : Nat) : Phase5.finish.eval (k+5) = Phase6.start.eval (k+5) := by
  simp [Phase5.finish,Phase6.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge5 (k : Nat) : run0 table (22*(k+5)+108) (Phase5.start.eval (k+5)) = some (Phase6.start.eval (k+5)) := by
  rw [← link5 k]
  exact Phase5.advance (k+5)
theorem link6 (k : Nat) : Phase6.finish.eval (k+5) = Phase7.start.eval (k+6) := by
  simp [Phase6.finish,Phase7.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge6 (k : Nat) : run0 table (22*(k+5)+60) (Phase6.start.eval (k+5)) = some (Phase7.start.eval (k+6)) := by
  rw [← link6 k]
  exact Phase6.advance (k+5)
theorem link7 (k : Nat) : Phase7.finish.eval (k+6) = Phase8.start.eval (k+6) := by
  simp [Phase7.finish,Phase8.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge7 (k : Nat) : run0 table (22*(k+6)+104) (Phase7.start.eval (k+6)) = some (Phase8.start.eval (k+6)) := by
  rw [← link7 k]
  exact Phase7.advance (k+6)
theorem link8 (k : Nat) : Phase8.finish.eval (k+6) = Phase9.start.eval (k+7) := by
  simp [Phase8.finish,Phase9.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge8 (k : Nat) : run0 table (22*(k+6)+60) (Phase8.start.eval (k+6)) = some (Phase9.start.eval (k+7)) := by
  rw [← link8 k]
  exact Phase8.advance (k+6)
theorem link9 (k : Nat) : Phase9.finish.eval (k+7) = Phase10.start.eval (k+7) := by
  simp [Phase9.finish,Phase10.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge9 (k : Nat) : run0 table (22*(k+7)+114) (Phase9.start.eval (k+7)) = some (Phase10.start.eval (k+7)) := by
  rw [← link9 k]
  exact Phase9.advance (k+7)
theorem link10 (k : Nat) : Phase10.finish.eval (k+7) = Phase11.start.eval (k+8) := by
  simp [Phase10.finish,Phase11.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge10 (k : Nat) : run0 table (22*(k+7)+60) (Phase10.start.eval (k+7)) = some (Phase11.start.eval (k+8)) := by
  rw [← link10 k]
  exact Phase10.advance (k+7)
theorem link11 (k : Nat) : Phase11.finish.eval (k+8) = Phase12.start.eval (k+8) := by
  simp [Phase11.finish,Phase12.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge11 (k : Nat) : run0 table (22*(k+8)+100) (Phase11.start.eval (k+8)) = some (Phase12.start.eval (k+8)) := by
  rw [← link11 k]
  exact Phase11.advance (k+8)
theorem link12 (k : Nat) : Phase12.finish.eval (k+8) = Phase13.start.eval (k+9) := by
  simp [Phase12.finish,Phase13.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge12 (k : Nat) : run0 table (22*(k+8)+60) (Phase12.start.eval (k+8)) = some (Phase13.start.eval (k+9)) := by
  rw [← link12 k]
  exact Phase12.advance (k+8)
theorem link13 (k : Nat) : Phase13.finish.eval (k+9) = Phase14.start.eval (k+9) := by
  simp [Phase13.finish,Phase14.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge13 (k : Nat) : run0 table (22*(k+9)+112) (Phase13.start.eval (k+9)) = some (Phase14.start.eval (k+9)) := by
  rw [← link13 k]
  exact Phase13.advance (k+9)
theorem link14 (k : Nat) : Phase14.finish.eval (k+9) = Phase15.start.eval (k+10) := by
  simp [Phase14.finish,Phase15.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge14 (k : Nat) : run0 table (22*(k+9)+60) (Phase14.start.eval (k+9)) = some (Phase15.start.eval (k+10)) := by
  rw [← link14 k]
  exact Phase14.advance (k+9)
theorem link15 (k : Nat) : Phase15.finish.eval (k+10) = Phase16.start.eval (k+10) := by
  simp [Phase15.finish,Phase16.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge15 (k : Nat) : run0 table (22*(k+10)+104) (Phase15.start.eval (k+10)) = some (Phase16.start.eval (k+10)) := by
  rw [← link15 k]
  exact Phase15.advance (k+10)
theorem link16 (k : Nat) : Phase16.finish.eval (k+10) = Phase17.start.eval (k+11) := by
  simp [Phase16.finish,Phase17.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge16 (k : Nat) : run0 table (22*(k+10)+60) (Phase16.start.eval (k+10)) = some (Phase17.start.eval (k+11)) := by
  rw [← link16 k]
  exact Phase16.advance (k+10)
theorem link17 (k : Nat) : Phase17.finish.eval (k+11) = Phase18.start.eval (k+11) := by
  simp [Phase17.finish,Phase18.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge17 (k : Nat) : run0 table (22*(k+11)+140) (Phase17.start.eval (k+11)) = some (Phase18.start.eval (k+11)) := by
  rw [← link17 k]
  exact Phase17.advance (k+11)
theorem link18 (k : Nat) : Phase18.finish.eval (k+11) = Phase19.start.eval (k+12) := by
  simp [Phase18.finish,Phase19.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge18 (k : Nat) : run0 table (22*(k+11)+60) (Phase18.start.eval (k+11)) = some (Phase19.start.eval (k+12)) := by
  rw [← link18 k]
  exact Phase18.advance (k+11)
theorem link19 (k : Nat) : Phase19.finish.eval (k+12) = Phase20.start.eval (k+12) := by
  simp [Phase19.finish,Phase20.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge19 (k : Nat) : run0 table (22*(k+12)+156) (Phase19.start.eval (k+12)) = some (Phase20.start.eval (k+12)) := by
  rw [← link19 k]
  exact Phase19.advance (k+12)
theorem link20 (k : Nat) : Phase20.finish.eval (k+12) = Phase21.start.eval (k+13) := by
  simp [Phase20.finish,Phase21.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge20 (k : Nat) : run0 table (22*(k+12)+60) (Phase20.start.eval (k+12)) = some (Phase21.start.eval (k+13)) := by
  rw [← link20 k]
  exact Phase20.advance (k+12)
theorem link21 (k : Nat) : Phase21.finish.eval (k+13) = Phase22.start.eval (k+13) := by
  simp [Phase21.finish,Phase22.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge21 (k : Nat) : run0 table (22*(k+13)+96) (Phase21.start.eval (k+13)) = some (Phase22.start.eval (k+13)) := by
  rw [← link21 k]
  exact Phase21.advance (k+13)
theorem link22 (k : Nat) : Phase22.finish.eval (k+13) = Phase23.start.eval (k+14) := by
  simp [Phase22.finish,Phase23.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge22 (k : Nat) : run0 table (22*(k+13)+60) (Phase22.start.eval (k+13)) = some (Phase23.start.eval (k+14)) := by
  rw [← link22 k]
  exact Phase22.advance (k+13)
theorem link23 (k : Nat) : Phase23.finish.eval (k+14) = Phase24.start.eval (k+14) := by
  simp [Phase23.finish,Phase24.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge23 (k : Nat) : run0 table (22*(k+14)+114) (Phase23.start.eval (k+14)) = some (Phase24.start.eval (k+14)) := by
  rw [← link23 k]
  exact Phase23.advance (k+14)
theorem link24 (k : Nat) : Phase24.finish.eval (k+14) = Phase25.start.eval (k+15) := by
  simp [Phase24.finish,Phase25.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge24 (k : Nat) : run0 table (22*(k+14)+60) (Phase24.start.eval (k+14)) = some (Phase25.start.eval (k+15)) := by
  rw [← link24 k]
  exact Phase24.advance (k+14)
theorem link25 (k : Nat) : Phase25.finish.eval (k+15) = Phase26.start.eval (k+15) := by
  simp [Phase25.finish,Phase26.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge25 (k : Nat) : run0 table (22*(k+15)+96) (Phase25.start.eval (k+15)) = some (Phase26.start.eval (k+15)) := by
  rw [← link25 k]
  exact Phase25.advance (k+15)
theorem link26 (k : Nat) : Phase26.finish.eval (k+15) = Phase27.start.eval (k+16) := by
  simp [Phase26.finish,Phase27.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge26 (k : Nat) : run0 table (22*(k+15)+60) (Phase26.start.eval (k+15)) = some (Phase27.start.eval (k+16)) := by
  rw [← link26 k]
  exact Phase26.advance (k+15)
theorem link27 (k : Nat) : Phase27.finish.eval (k+16) = Phase0.start.eval (k+16) := by
  simp [Phase27.finish,Phase0.start,PZ.eval,Word.eval,rep,w,List.append_assoc]
theorem edge27 (k : Nat) : run0 table (22*(k+16)+94) (Phase27.start.eval (k+16)) = some (Phase0.start.eval (k+16)) := by
  rw [← link27 k]
  exact Phase27.advance (k+16)
theorem epoch (k : Nat) : run0 table (616*k+7926) (Phase0.start.eval (k+2)) = some (Phase0.start.eval (k+16)) := by
  rw [show 616*k+7926=(22*(k+2)+60)+(22*(k+3)+96)+(22*(k+3)+60)+(22*(k+4)+108)+(22*(k+4)+60)+(22*(k+5)+108)+(22*(k+5)+60)+(22*(k+6)+104)+(22*(k+6)+60)+(22*(k+7)+114)+(22*(k+7)+60)+(22*(k+8)+100)+(22*(k+8)+60)+(22*(k+9)+112)+(22*(k+9)+60)+(22*(k+10)+104)+(22*(k+10)+60)+(22*(k+11)+140)+(22*(k+11)+60)+(22*(k+12)+156)+(22*(k+12)+60)+(22*(k+13)+96)+(22*(k+13)+60)+(22*(k+14)+114)+(22*(k+14)+60)+(22*(k+15)+96)+(22*(k+15)+60)+(22*(k+16)+94) by omega]
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (edge0 k) (edge1 k)) (edge2 k)) (edge3 k)) (edge4 k)) (edge5 k)) (edge6 k)) (edge7 k)) (edge8 k)) (edge9 k)) (edge10 k)) (edge11 k)) (edge12 k)) (edge13 k)) (edge14 k)) (edge15 k)) (edge16 k)) (edge17 k)) (edge18 k)) (edge19 k)) (edge20 k)) (edge21 k)) (edge22 k)) (edge23 k)) (edge24 k)) (edge25 k)) (edge26 k)) (edge27 k))
theorem seed0 : run0 table 40 ⟨0,w "",w ""⟩ = some ⟨0,w "001011011",w "1"⟩ := rfl
theorem seed40 : run0 table 40 ⟨0,w "001011011",w "1"⟩ = some ⟨3,w "1011011",w "00101"⟩ := rfl
theorem seed80 : run0 table 40 ⟨3,w "1011011",w "00101"⟩ = some ⟨1,w "11011",w "00100101"⟩ := rfl
theorem seed120 : run0 table 40 ⟨1,w "11011",w "00100101"⟩ = some ⟨3,w "00101011011011011",w ""⟩ := rfl
theorem seed160 : run0 table 40 ⟨3,w "00101011011011011",w ""⟩ = some ⟨1,w "11011011011",w "0010101"⟩ := rfl
theorem seed200 : run0 table 40 ⟨1,w "11011011011",w "0010101"⟩ = some ⟨1,w "01011011011",w "010010101"⟩ := rfl
theorem seed240 : run0 table 40 ⟨1,w "01011011011",w "010010101"⟩ = some ⟨4,w "1011011011011",w "1001011"⟩ := rfl
theorem seed280 : run0 table 40 ⟨4,w "1011011011011",w "1001011"⟩ = some ⟨5,w "111011011",w "0001001001011"⟩ := rfl
theorem seed320 : run0 table 40 ⟨5,w "111011011",w "0001001001011"⟩ = some ⟨4,w "10001011011011011011011",w "1001"⟩ := rfl
theorem seed360 : run0 table 40 ⟨4,w "10001011011011011011011",w "1001"⟩ = some ⟨4,w "101101101011011011011011011",w "101"⟩ := rfl
theorem seed400 : run0 table 40 ⟨4,w "101101101011011011011011011",w "101"⟩ = some ⟨5,w "011011011",w "010010010010100100101"⟩ := rfl
theorem seed440 : run0 table 16 ⟨5,w "011011011",w "010010010010100100101"⟩ = some ⟨1,w "",w "0010010010010010010010100100101"⟩ := rfl
def family (k : Nat) : Z0 := Phase0.start.eval (14*k+2)
theorem first : run0 table 456 ⟨0,[],[]⟩ = some (family 0) := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed40) seed80) seed120) seed160) seed200) seed240) seed280) seed320) seed360) seed400) seed440)
theorem growth (k : Nat) : run0 table (616*(14*k)+7926) (family k) = some (family (k+1)) := by
  unfold family
  rw [show 14*(k+1)+2=14*k+16 by omega]
  exact epoch (14*k)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 456 (fun k => 616*(14*k)+7926) first (by intro; omega) growth m hm
#print axioms never
end BB6.Agent32Raw30OneREOneLER2
