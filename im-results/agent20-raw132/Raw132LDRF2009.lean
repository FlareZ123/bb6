import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20Raw132LDRF2009
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Exact 1LD/1RF residual 2009; D1 is unassigned. -/
def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨false,false,0⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,false,0⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,true,3⟩)
  | 3, false => some (some ⟨false,true,4⟩)
  | 4, false => some (some ⟨true,false,3⟩)
  | 4, true => some (some ⟨true,true,5⟩)
  | 5, false => some (some ⟨false,false,1⟩)
  | 5, true => some (some ⟨true,true,0⟩)
  | _, _ => none

def prefixBits : List Bool := [false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true]
def block : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true]
def rightFrame : List Bool := [true,true,false,false,true,true,true,true,false]
def code : List Bool := [true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false]
def base : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true]
def returnFrame : List Bool := [false,false,false,false,false,false,true]
def tail0 : List Bool := [false,false,true,false,false,false,true,false,false,true,false]
def tail1 : List Bool := [false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false]
def tail2 : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false]
def tail3 : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false]

def config (n : Nat) (tail : List Bool) : Z0 :=
  ⟨0,[],prefixBits ++ rep block n ++ tail⟩

theorem entry (R : List Bool) :
    run0 table 181 ⟨0,[],prefixBits ++ R⟩ =
      some ⟨5,rightFrame ++ base,R⟩ := by rfl

theorem push (L R : List Bool) :
    run0 table 221 ⟨5,rightFrame ++ L,block ++ R⟩ =
      some ⟨5,rightFrame ++ code ++ L,R⟩ := by rfl

theorem pop (L R : List Bool) :
    run0 table 115 ⟨0,code ++ L,returnFrame ++ R⟩ =
      some ⟨0,L,returnFrame ++ block ++ R⟩ := by rfl

theorem finish (R : List Bool) :
    run0 table 48 ⟨0,base,returnFrame ++ R⟩ =
      some ⟨0,[],prefixBits ++ R⟩ := by rfl

theorem terminal0 (L : List Bool) :
    run0 table 193 ⟨5,rightFrame ++ L,tail0⟩ =
      some ⟨0,L,returnFrame ++ tail1⟩ := by rfl

theorem terminal1 (L : List Bool) :
    run0 table 217 ⟨5,rightFrame ++ L,tail1⟩ =
      some ⟨0,L,returnFrame ++ tail2⟩ := by rfl

theorem terminal2 (L : List Bool) :
    run0 table 501 ⟨5,rightFrame ++ L,tail2⟩ =
      some ⟨0,L,returnFrame ++ tail3⟩ := by rfl

theorem terminal3 (L : List Bool) :
    run0 table 387 ⟨5,rightFrame ++ L,tail3⟩ =
      some ⟨0,L,returnFrame ++ block ++ tail0⟩ := by rfl

/-- Pump the common 31-bit tape block across arbitrary repetition counts. -/
theorem pass (n k : Nat) (T U : List Bool)
    (terminal : ∀ L, run0 table k ⟨5,rightFrame ++ L,T⟩ =
      some ⟨0,L,returnFrame ++ U⟩) :
    run0 table (181 + 221*n + k + 115*n + 48) (config n T) =
      some (config n U) := by
  have h0 := entry (rep block n ++ T)
  have h1 : run0 table (221*n) ⟨5,rightFrame ++ base,rep block n ++ T⟩ =
      some ⟨5,rightFrame ++ rep code n ++ base,T⟩ := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      sweepR table 5 rightFrame [] block code 221 push n base T
  have h2 := terminal (rep code n ++ base)
  have h3 : run0 table (115*n) ⟨0,rep code n ++ base,returnFrame ++ U⟩ =
      some ⟨0,base,returnFrame ++ rep block n ++ U⟩ := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      sweepL table 0 [] returnFrame code block 115 pop n base U
  have h4 := finish (rep block n ++ U)
  simp only [List.append_assoc] at h0 h1 h2 h3 h4
  simpa only [config,List.append_assoc] using
    join0 (join0 (join0 (join0 h0 h1) h2) h3) h4

theorem step0 (n : Nat) :
    run0 table (422+336*n) (config n tail0) = some (config n tail1) := by
  rw [show 422+336*n=181+221*n+193+115*n+48 by omega]
  exact pass n 193 tail0 tail1 terminal0

theorem step1 (n : Nat) :
    run0 table (446+336*n) (config n tail1) = some (config n tail2) := by
  rw [show 446+336*n=181+221*n+217+115*n+48 by omega]
  exact pass n 217 tail1 tail2 terminal1

theorem step2 (n : Nat) :
    run0 table (730+336*n) (config n tail2) = some (config n tail3) := by
  rw [show 730+336*n=181+221*n+501+115*n+48 by omega]
  exact pass n 501 tail2 tail3 terminal2

theorem step3 (n : Nat) :
    run0 table (616+336*n) (config n tail3) = some (config (n+1) tail0) := by
  rw [show 616+336*n=181+221*n+387+115*n+48 by omega]
  have h := pass n 387 tail3 (block ++ tail0) (by
    intro L
    simpa only [List.append_assoc] using terminal3 L)
  have heq : config n (block ++ tail0) = config (n+1) tail0 := by
    have hp : rep block n ++ block = rep block (n+1) := rep_snoc block n
    have ht := congrArg (fun x : List Bool => x ++ tail0) hp
    have hc := congrArg (fun x : List Bool => (⟨0,[],prefixBits ++ x⟩ : Z0)) ht
    simpa only [config,List.append_assoc] using hc
  rw [← heq]
  exact h

def family (n : Nat) : Z0 := config (n+1) tail0
def cost (n : Nat) : Nat := 2214+1344*(n+1)

theorem first : run0 table 3144 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) :
    run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := join0 (join0 (join0 (step0 (n+1)) (step1 (n+1))) (step2 (n+1))) (step3 (n+1))
  rw [cost,show 2214+1344*(n+1)=(422+336*(n+1))+(446+336*(n+1))+
    (730+336*(n+1))+(616+336*(n+1)) by omega]
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 3144 cost first (fun n => by unfold cost; omega) growth m hm

#print axioms growth
#print axioms never
end BB6.Agent20Raw132LDRF2009
