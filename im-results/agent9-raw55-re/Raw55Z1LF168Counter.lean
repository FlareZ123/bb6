import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Z1LF168
open BB6Coverage BB6Coverage.Agent31Pump

/-- Raw55 E1=0RC, C1=1LF, discovery leaf 168, A1 unspecified. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def recBlock : List Bool := [true,true,false]
def zeroBlock : List Bool := [false,false,false]
def suffix : List Bool := [true,false,true,false,true,false,true,true,true,true,true]
def packet (k : Nat) := rep recBlock k ++ suffix

/-- The most significant one is implicit in the word of lower digits. -/
def code : List Bool → List Bool
  | [] => [true]
  | b::ds => b::false::false::code ds

def inc : List Bool → List Bool
  | [] => [false]
  | false::ds => true::ds
  | true::ds => false::inc ds

def carries : List Bool → Nat
  | [] => 1
  | false::_ => 0
  | true::ds => 1+carries ds

def frame (ds : List Bool) (k : Nat) : Z0 :=
  ⟨0,false::code ds,packet k⟩

theorem packet_head (k : Nat) : ∃ U, packet k = true::U := by
  cases k <;> exact ⟨_,rfl⟩

theorem carryOne (L U : List Bool) :
    run0 table 5 ⟨0,false::true::false::false::L,true::U⟩ =
      some ⟨0,false::L,recBlock++true::U⟩ := by rfl

theorem carryLast (U : List Bool) :
    run0 table 5 ⟨0,[false,true],true::U⟩ =
      some ⟨0,[],recBlock++true::U⟩ := by rfl

theorem enterZero (L U : List Bool) :
    run0 table 4 ⟨0,false::false::false::false::L,true::U⟩ =
      some ⟨2,false::true::false::false::L,true::U⟩ := by rfl

theorem enterBlank (U : List Bool) :
    run0 table 4 ⟨0,[],true::U⟩ =
      some ⟨2,[false,true],true::U⟩ := by rfl

theorem scanOne (L U : List Bool) :
    run0 table 3 ⟨2,false::L,recBlock++U⟩ =
      some ⟨2,false::(zeroBlock++L),U⟩ := by rfl

theorem endScan (L : List Bool) :
    run0 table 4 ⟨2,false::L,suffix⟩ =
      some ⟨0,false::L,suffix⟩ := by rfl

theorem scanAll (k : Nat) (L : List Bool) :
    run0 table (3*k) ⟨2,false::L,packet k⟩ =
      some ⟨2,false::(rep zeroBlock k++L),suffix⟩ := by
  simpa only [packet,List.nil_append,List.singleton_append,List.append_assoc] using
    sweepR table 2 [false] [] recBlock zeroBlock 3
      (by intro L R; exact scanOne L R) k L suffix

theorem finish (k : Nat) (L : List Bool) :
    run0 table (3*k+4) ⟨2,false::L,packet k⟩ =
      some ⟨0,false::(rep zeroBlock k++L),suffix⟩ :=
  join0 (scanAll k L) (endScan (rep zeroBlock k++L))

theorem packet_succ (k : Nat) : packet (k+1) = recBlock++packet k := by
  simp only [packet,rep,List.append_assoc]

theorem zeros_succ (k : Nat) (L : List Bool) :
    rep zeroBlock (k+1)++L = rep zeroBlock k++(zeroBlock++L) := by
  rw [← List.append_assoc,rep_snoc]
  rfl

/-- Every binary increment is a finite live computation, regardless of word length
    or the number of carry records already written to the right. -/
theorem advanceAux (ds : List Bool) (k : Nat) :
    run0 table (8+3*k+8*carries ds) (frame ds k) =
      some ⟨0,false::(rep zeroBlock k++code (inc ds)),suffix⟩ := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨U,hU⟩ := packet_head k
    have h1 : run0 table 5 (frame [] k) =
        some ⟨0,[],packet (k+1)⟩ := by
      simpa only [frame,code,packet_succ,hU] using carryLast U
    obtain ⟨V,hV⟩ := packet_head (k+1)
    have h2 : run0 table 4 ⟨0,[],packet (k+1)⟩ =
        some ⟨2,[false,true],packet (k+1)⟩ := by
      rw [hV]
      exact enterBlank V
    have H := join0 (join0 h1 h2) (finish (k+1) [true])
    rw [zeros_succ] at H
    rw [show 8+3*k+8*carries [] = 5+4+(3*(k+1)+4) by simp [carries]; omega]
    exact H
  | cons b ds ih =>
    obtain ⟨U,hU⟩ := packet_head k
    cases b with
    | false =>
      have h1 : run0 table 4 (frame (false::ds) k) =
          some ⟨2,false::true::false::false::code ds,packet k⟩ := by
        simpa only [frame,code,hU] using enterZero (code ds) U
      have H := join0 h1 (finish k (true::false::false::code ds))
      rw [show 8+3*k+8*carries (false::ds) = 4+(3*k+4) by simp [carries]; omega]
      exact H
    | true =>
      have h1 : run0 table 5 (frame (true::ds) k) =
          some (frame ds (k+1)) := by
        simpa only [frame,code,packet_succ,hU] using carryOne (code ds) U
      have H := join0 h1 (ih (k+1))
      rw [zeros_succ] at H
      rw [show 8+3*k+8*carries (true::ds) =
        5+(8+3*(k+1)+8*carries ds) by simp [carries]; omega]
      exact H

def word : Nat → List Bool
  | 0 => []
  | n+1 => inc (word n)

def family (n : Nat) : Z0 := frame (word n) 0
def cost (n : Nat) : Nat := 8+8*carries (word n)

theorem first : run0 table 122 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega

theorem growth (n : Nat) :
    run0 table (cost n) (family n) = some (family (n+1)) := by
  simpa only [family,cost,word,frame,packet,rep,List.nil_append,Nat.mul_zero,Nat.add_zero] using
    advanceAux (word n) 0

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 122 cost first positive growth m hm

#print axioms first
#print axioms advanceAux
#print axioms never
end BB6.Agent9Raw55Z1LF168
