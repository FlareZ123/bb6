import Agent16MultiSubst
import Agent16CounterInvariant
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi

def b (s : String) : List Bool := s.toList.map (· == '1')
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def env (n k m r : Nat) : Nat → Nat
  | 0 => n
  | 1 => k
  | 2 => m
  | _ => r

def fWord : W := (.periodic (b "1111110011100111") (b "00111") 0 (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))
def gWord : W := (.periodic (b "1111110011100111") (b "00111") 0 (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))
def F (n k m r : Nat) : Z0 := ⟨1,[],fWord.eval (env n k m r)⟩
def G (n k r : Nat) : Z0 := ⟨1,[],gWord.eval (env n k 0 r)⟩

def decIn : Nat → Binding
  | 0 => .variable 0 0
  | 1 => .variable 1 0
  | 2 => .variable 2 1
  | _ => .variable 3 0

theorem decIn_env (n k m r : Nat) :
    (fun v => (decIn v).eval (env n k m r)) = env n k (m+1) r := by
  funext v
  rcases v with _ | v
  · simp [decIn,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [decIn,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [decIn,Binding.eval,env] <;> omega
  · simp [decIn,Binding.eval,env] <;> omega

def decOut : Nat → Binding
  | 0 => .variable 0 10
  | 1 => .variable 1 2
  | 2 => .variable 2 0
  | _ => .variable 3 3

theorem decOut_env (n k m r : Nat) :
    (fun v => (decOut v).eval (env n k m r)) = env (n+10) (k+2) m (r+3) := by
  funext v
  rcases v with _ | v
  · simp [decOut,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [decOut,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [decOut,Binding.eval,env] <;> omega
  · simp [decOut,Binding.eval,env] <;> omega

def zeroIn : Nat → Binding
  | 0 => .variable 0 0
  | 1 => .variable 1 0
  | 2 => .constant 0
  | _ => .variable 3 0

theorem zeroIn_env (n k r : Nat) :
    (fun v => (zeroIn v).eval (env n k 0 r)) = env n k 0 r := by
  funext v
  rcases v with _ | v
  · simp [zeroIn,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [zeroIn,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [zeroIn,Binding.eval,env] <;> omega
  · simp [zeroIn,Binding.eval,env] <;> omega

def zeroOut : Nat → Binding
  | 0 => .variable 0 10
  | 1 => .variable 1 1
  | 2 => .constant 0
  | _ => .variable 3 3

theorem zeroOut_env (n k r : Nat) :
    (fun v => (zeroOut v).eval (env n k 0 r)) = env (n+10) (k+1) 0 (r+3) := by
  funext v
  rcases v with _ | v
  · simp [zeroOut,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [zeroOut,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [zeroOut,Binding.eval,env] <;> omega
  · simp [zeroOut,Binding.eval,env] <;> omega

def resetIn : Nat → Binding
  | 0 => .variable 0 0
  | 1 => .variable 1 0
  | 2 => .constant 0
  | _ => .variable 3 0

theorem resetIn_env (n k r : Nat) :
    (fun v => (resetIn v).eval (env n k 0 r)) = env n k 0 r := by
  funext v
  rcases v with _ | v
  · simp [resetIn,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [resetIn,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [resetIn,Binding.eval,env] <;> omega
  · simp [resetIn,Binding.eval,env] <;> omega

def resetOut : Nat → Binding
  | 0 => .variable 0 10
  | 1 => .variable 1 2
  | 2 => .variable 3 1
  | _ => .constant 2

theorem resetOut_env (n k r : Nat) :
    (fun v => (resetOut v).eval (env n k 0 r)) = env (n+10) (k+2) (r+1) 2 := by
  funext v
  rcases v with _ | v
  · simp [resetOut,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [resetOut,Binding.eval,env] <;> omega
  rcases v with _ | v
  · simp [resetOut,Binding.eval,env] <;> omega
  · simp [resetOut,Binding.eval,env] <;> omega

end BB6Coverage.Agent16.Raw44Multi594Packed
