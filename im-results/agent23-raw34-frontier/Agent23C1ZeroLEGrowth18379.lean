import SweepPumping
import Raw34Plan
open BB6Coverage BB6.Agent50Raw34Plan BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1ZeroLE.Growth18379

/- Exact source zipper candidate; local compiler unavailable in the
   originating invocation. Do not count until source gate passes. -/
def p : PartialMachine := table [21,0,22,7,11,6,16,23,25,2,25,15]
def tt (n : Nat) : List Bool := rep [true,true] n
def ft (n : Nat) : List Bool := rep [false,true] n

def gate (n : Nat) : Z0 := ⟨0,[],[false,false,false,true,false,true] ++ ft n⟩
def mid (j k : Nat) : Z0 :=
  ⟨0,[false,true,true] ++ tt j,[false,false,true,true] ++ ft k⟩
def stop (j : Nat) : Z0 := ⟨0,[false,true,true] ++ tt j,[false,false,true]⟩
def drain (j : Nat) : Z0 := ⟨5,[true] ++ tt (j+3),[]⟩

theorem setup (n : Nat) : run0 p 10 (gate n) = some (mid 0 n) := by rfl

theorem midStep (j k : Nat) :
    run0 p 8 (mid j (k+1)) = some (mid (j+1) k) := by rfl

theorem midReduce (j k : Nat) :
    run0 p (8*k) (mid j k) = some (mid (j+k) 0) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have h := join0 (midStep j k) (ih (j+1))
    have hc : 8+8*k = 8*(k+1) := by omega
    have hj : j+1+k = j+(k+1) := by omega
    simpa only [hc,hj,Nat.succ_eq_add_one] using h

theorem midLast (j : Nat) : run0 p 8 (mid j 0) = some (stop (j+1)) := by rfl

theorem finishStart (j : Nat) : run0 p 8 (stop j) = some (drain j) := by rfl

theorem drainStep (L R : List Bool) :
    run0 p 2 ⟨5,[true]++[true,true]++L,R⟩ =
      some ⟨5,[true]++L,[false,true]++R⟩ := by rfl

theorem drainAll (j : Nat) :
    run0 p (2*(j+3)) (drain j) = some ⟨5,[true],ft (j+3)⟩ := by
  simpa only [drain,tt,ft,List.append_nil,List.nil_append] using
    sweepL p 5 [true] [] [true,true] [false,true] 2 drainStep (j+3) [] []

theorem drainEnd (j : Nat) :
    run0 p 4 ⟨5,[true],ft (j+3)⟩ = some (gate (j+1)) := by rfl

theorem returnStep (n : Nat) :
    run0 p (10*n+38) (gate n) = some (gate (n+2)) := by
  have h2 : run0 p (8*n) (mid 0 n) = some (mid n 0) := by
    simpa only [Nat.zero_add] using midReduce 0 n
  have h := join0 (setup n)
    (join0 h2 (join0 (midLast n)
      (join0 (finishStart (n+1))
        (join0 (drainAll (n+1)) (drainEnd (n+1))))))
  have hc : 10+(8*n+(8+(8+(2*(n+1+3)+4)))) = 10*n+38 := by omega
  simpa only [hc] using h

def family (n : Nat) : Z0 := gate (2*n)
def cost (n : Nat) : Nat := 10*(2*n)+38

theorem first : run0 p 18 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega
theorem growth (n : Nat) :
    run0 p (cost n) (family n) = some (family (n+1)) := by
  simpa only [cost,family,Nat.mul_succ] using returnStep (2*n)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 18 cost first positive growth m hm

#print axioms returnStep
#print axioms never
end BB6.Agent23C1ZeroLE.Growth18379
