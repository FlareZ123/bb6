import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55LF0LE
open BB6Coverage BB6Coverage.Agent31Pump

/-- Three exact two-hole cylinders under Raw55 E1=1LF, F0=0LE. -/
inductive Kind where
  | ldle | ldre | lfre
  deriving DecidableEq, Repr

def table (kind : Kind) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some (match kind with
      | .lfre => ⟨false,false,5⟩
      | _ => ⟨false,false,3⟩))
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some (match kind with
      | .ldle => ⟨false,false,4⟩
      | _ => ⟨false,true,4⟩))
  | _,_ => none

def inputBlock : List Bool := [true,false,true,false]
def leftBlock : List Bool := [true,false,true,true]
def outputBlock : List Bool := [false,true,false,true]
def pairCost : Kind → Nat
  | .ldle => 2
  | _ => 4
def blockCost : Kind → Nat
  | .ldle => 4
  | _ => 6

def family (k : Nat) : Z0 :=
  ⟨0,[],[false,false] ++ rep inputBlock k ++ leftBlock⟩

def cost (kind : Kind) (k : Nat) : Nat :=
  10*k+15+8+pairCost kind+blockCost kind*(k+1)+1

theorem first (kind : Kind) : run0 (table kind) 11 ⟨0,[],[]⟩ =
    some (family 0) := by
  cases kind <;> rfl

/-- A pair of rightward transfers, with both protected tails arbitrary. -/
theorem forwardBlock (kind : Kind) (L R : List Bool) :
    run0 (table kind) 10
      ⟨0,[false]++L,[false,false]++inputBlock++R⟩ =
    some ⟨0,[false]++leftBlock++L,[false,false]++R⟩ := by
  cases kind <;> rfl

/-- The three final five-step transfers; right stack becomes exactly [0]. -/
theorem forwardFinish (kind : Kind) (L : List Bool) :
    run0 (table kind) 15 ⟨0,false::L,[false,false]++leftBlock⟩ =
    some ⟨0,false::true::(leftBlock++L),[false]⟩ := by
  cases kind <;> rfl

theorem forward (kind : Kind) (k : Nat) :
    run0 (table kind) (10*k+15) (family k) =
    some ⟨0,false::true::rep leftBlock (k+1),[false]⟩ := by
  have hs := sweepR (table kind) 0 [false] [false,false] inputBlock leftBlock 10
    (forwardBlock kind) k [] leftBlock
  simp only [List.append_nil] at hs
  have ht := forwardFinish kind (rep leftBlock k)
  have h := join0 hs ht
  -- Adding a single explicit scanned zero to the empty left stack does not
  -- change the first A0 step, so the positive run has exactly the same result.
  change run0 (table kind) (10*k+15)
    ⟨0,[false],[false,false]++rep inputBlock k++leftBlock⟩ = _
  exact h

theorem turn (kind : Kind) (L : List Bool) :
    run0 (table kind) 8 ⟨0,false::true::L,[false]⟩ =
    some ⟨4,true::true::L,[false,true,true]⟩ := by
  cases kind <;> rfl

theorem leftPair (kind : Kind) (L R : List Bool) :
    run0 (table kind) (pairCost kind) ⟨4,true::true::L,R⟩ =
    some ⟨4,L,[false,true]++R⟩ := by
  cases kind <;> rfl

theorem leftTransfer (kind : Kind) (L R : List Bool) :
    run0 (table kind) (blockCost kind) ⟨4,leftBlock++L,R⟩ =
    some ⟨4,L,outputBlock++R⟩ := by
  cases kind <;> rfl

theorem returnWord (n : Nat) :
    false :: (rep outputBlock n ++ [false,true,false,true,true]) =
    [false,false] ++ rep inputBlock n ++ leftBlock := by
  have h := rotate false [true,false,true] n
  change [false] ++ rep inputBlock n = rep outputBlock n ++ [false] at h
  calc
    _ = [false] ++ ((rep outputBlock n ++ [false]) ++ leftBlock) := by
      simp only [List.append_assoc] <;> rfl
    _ = [false] ++ (([false] ++ rep inputBlock n) ++ leftBlock) := by rw [← h]
    _ = _ := by rfl

theorem lastStep (kind : Kind) (n : Nat) :
    run0 (table kind) 1
      ⟨4,[],rep outputBlock n ++ [false,true,false,true,true]⟩ =
    some (family n) := by
  change some (⟨0,[],false::(rep outputBlock n ++ [false,true,false,true,true])⟩ : Z0)
    = some (family n)
  rw [returnWord] <;> rfl

theorem growth (kind : Kind) (k : Nat) :
    run0 (table kind) (cost kind k) (family k) = some (family (k+1)) := by
  have h1 := forward kind k
  have h2 := turn kind (rep leftBlock (k+1))
  have h3 := leftPair kind (rep leftBlock (k+1)) [false,true,true]
  have h4 := sweepL (table kind) 4 [] [] leftBlock outputBlock (blockCost kind)
    (by intro L R; simpa only [List.nil_append] using leftTransfer kind L R)
    (k+1) [] [false,true,false,true,true]
  simp only [List.nil_append,List.append_nil] at h4
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) (lastStep kind (k+1))

theorem cost_closed (kind : Kind) (k : Nat) :
    cost kind k = match kind with
      | .ldle => 14*k+30
      | _ => 16*k+34 := by
  cases kind <;> simp only [cost,pairCost,blockCost] <;> omega

theorem never (kind : Kind) (m : Machine) (hm : compatible (table kind) m) :
    NeverHalts m :=
  never_of_growth (table kind) family 11 (cost kind) (first kind)
    (by intro k; cases kind <;> simp only [cost,pairCost,blockCost] <;> omega)
    (growth kind) m hm

#print axioms first
#print axioms forward
#print axioms growth
#print axioms cost_closed
#print axioms never
end BB6.Agent9Raw55LF0LE
