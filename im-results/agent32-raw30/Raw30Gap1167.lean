import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Gap1167
open BB6Coverage BB6Coverage.Agent31Pump
-- Literal table 1RB0LD1RC1LE0RD0LB1LB---1RF1LA0RB0RF
-- D1 is the only unassigned query.
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

-- Gap pairs (1,b+1) and (2,b); the trailing unpaired one is the sentinel.
inductive Word where
  | nil : Word
  | one : Nat → Word → Word
  | two : Nat → Word → Word

def Z (n : Nat) := rep [false] n
def O (n : Nat) := rep [true] n

def bits : Word → List Bool
  | .nil => [true]
  | .one b w => [true,false,true,false] ++ Z b ++ bits w
  | .two b w => [true,false,false,true] ++ Z b ++ bits w

def extra : Word → Nat
  | .one _ _ => 1
  | _ => 0

def advance : Word → Word
  | .nil => .one 0 .nil
  | .one b w => .two b w
  | .two b w => .one (b + extra w) (advance w)

def scanCost : Word → Nat
  | .nil => 16
  | .one _ _ => 9
  | .two b w => 6+3*b+scanCost w+(b+extra w+10)

theorem Zsu (n : Nat) : Z (n+1) = false :: Z n := rfl
theorem Osu (n : Nat) : O (n+1) = true :: O n := rfl

-- The two base exits consume two or one of the incoming leading ones.
theorem sentinel (R : List Bool) :
    run0 table 16 ⟨0,[true],[true,true]++R⟩ =
      some ⟨5,[true,true,false,true,false,true],R⟩ := rfl

theorem stopOne (L R : List Bool) :
    run0 table 9 ⟨0,[true,false,true,false]++L,[true,true]++R⟩ =
      some ⟨5,[true,true,false,false,true]++L,true::R⟩ := rfl

-- Carry through the gap-2 pair; build a double-zero delimiter on the right.
theorem carry6 (L R : List Bool) :
    run0 table 6 ⟨0,[true,false,false,true]++L,R⟩ =
      some ⟨0,L,[true,true,false,false]++R⟩ := rfl

theorem left3 (L R : List Bool) :
    run0 table 3 ⟨0,false::L,[true,true]++R⟩ =
      some ⟨0,L,[true,true,true]++R⟩ := rfl

theorem zeroSweep (n : Nat) (L R : List Bool) :
    run0 table (3*n) ⟨0,Z n++L,[true,true]++R⟩ =
      some ⟨0,L,[true,true]++O n++R⟩ := by
  have h := sweepL table 0 [] [true,true] [false] [true] 3 (by intro L R; exact left3 L R) n L R
  simpa only [Z,O,List.nil_append] using h

theorem right1 (L R : List Bool) :
    run0 table 1 ⟨5,true::L,true::R⟩ = some ⟨5,true::false::L,R⟩ := rfl

theorem oneSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨5,true::L,O n++R⟩ = some ⟨5,true::(Z n++L),R⟩ := by
  have h := sweepR table 5 [true] [] [true] [false] 1 (by intro L R; exact right1 L R) n L R
  simpa only [O,Z,Nat.one_mul,List.nil_append,List.cons_append] using h

theorem nextZero (L R : List Bool) :
    run0 table 1 ⟨5,true::L,false::R⟩ = some ⟨5,false::false::L,R⟩ := rfl

theorem delimiter9 (L R : List Bool) :
    run0 table 9 ⟨5,false::L,[false,true,true]++R⟩ =
      some ⟨5,[true,true,false,true]++L,R⟩ := rfl

-- Decode the delimiter and consume the two leading ones of the parent frame.
theorem returnBlock (n : Nat) (L R : List Bool) :
    run0 table (n+10) ⟨5,true::L,O n++[false,false,true,true]++R⟩ =
      some ⟨5,true::([true,false,true]++Z (n+1)++L),R⟩ := by
  have h := oneSweep n L ([false,false,true,true]++R)
  have g := nextZero (Z n++L) ([false,true,true]++R)
  have j := delimiter9 (false::(Z n++L)) R
  have H := join0 (join0 h g) j
  simpa only [Zsu,List.cons_append,List.nil_append,List.append_assoc,Nat.add_assoc] using H

-- Recursive, exact, positive-cost transducer on the finite gap word.
theorem scan (w : Word) (R : List Bool) :
    run0 table (scanCost w) ⟨0,bits w,[true,true]++R⟩ =
      some ⟨5,true::bits (advance w),O (extra w)++R⟩ := by
  induction w generalizing R with
  | nil => exact sentinel R
  | one b w ih => exact stopOne (Z b++bits w) R
  | two b w ih =>
    have h := carry6 (Z b++bits w) ([true,true]++R)
    have g := zeroSweep b (bits w) ([false,false,true,true]++R)
    have h' : run0 table 6 ⟨0,bits (.two b w),[true,true]++R⟩ =
        some ⟨0,Z b++bits w,[true,true]++([false,false,true,true]++R)⟩ := by
      simpa only [bits,List.append_assoc,List.cons_append,List.nil_append] using h
    have hg := join0 h' g
    have j := ih (O b++[false,false,true,true]++R)
    have j' : run0 table (scanCost w) ⟨0,bits w,[true,true]++O b++([false,false,true,true]++R)⟩ =
        some ⟨5,true::bits (advance w),O (extra w)++(O b++[false,false,true,true]++R)⟩ := by
      simpa only [List.append_assoc] using j
    have H := join0 hg j'
    have k := returnBlock (b+extra w) (bits (advance w)) R
    have k' : run0 table (b+extra w+10) ⟨5,true::bits (advance w),O (extra w)++(O b++[false,false,true,true]++R)⟩ =
        some ⟨5,true::bits (.one (b+extra w) (advance w)),R⟩ := by
      cases w <;> simp only [extra,Nat.add_zero,show O 0 = [] by rfl,show O 1 = [true] by rfl,Osu,bits,Zsu,List.nil_append,List.cons_append,List.append_assoc] at k ⊢ <;> exact k
    exact join0 H k'

-- Return from the right-hand reserve to the B0 sectionZ, with at least 3 zeros.
theorem start7 (L : List Bool) :
    run0 table 7 ⟨1,false::L,[]⟩ = some ⟨0,L,[true,true,false]⟩ := rfl

theorem finish2 (L : List Bool) :
    run0 table 2 ⟨5,true::L,[false]⟩ = some ⟨1,false::false::false::L,[]⟩ := rfl

def sectionZ (n : Nat) (w : Word) : Z0 := ⟨1,Z (n+1)++bits w,[]⟩
def nextN (n : Nat) (w : Word) := n+extra w+2
def sectionCost (n : Nat) (w : Word) := 7+3*n+scanCost w+(n+extra w)+2

theorem section_return (n : Nat) (w : Word) :
    run0 table (sectionCost n w) (sectionZ n w) = some (sectionZ (nextN n w) (advance w)) := by
  have h := start7 (Z n++bits w)
  have g := zeroSweep n (bits w) [false]
  have j := scan w (O n++[false])
  have hj := join0 (join0 h g) j
  have k := oneSweep (n+extra w) (bits (advance w)) [false]
  have k' : run0 table (n+extra w) ⟨5,true::bits (advance w),O (extra w)++(O n++[false])⟩ =
      some ⟨5,true::(Z (n+extra w)++bits (advance w)),[false]⟩ := by
    cases w <;> simp only [extra,Nat.add_zero,show O 0 = [] by rfl,show O 1 = [true] by rfl,Osu,List.nil_append,List.cons_append] at k ⊢ <;> exact k
  have f := finish2 (Z (n+extra w)++bits (advance w))
  have H := join0 (join0 hj k') f
  have e : nextN n w + 1 = ((n+extra w)+1)+1+1 := by unfold nextN; omega
  simp only [sectionZ,sectionCost,e,Zsu,List.cons_append,List.nil_append]
  exact H

def orbit : Nat → Nat × Word
  | 0 => (0,.nil)
  | n+1 => (nextN (orbit n).1 (orbit n).2,advance (orbit n).2)

def family (n : Nat) := sectionZ (orbit n).1 (orbit n).2
def cost (n : Nat) := sectionCost (orbit n).1 (orbit n).2

theorem entry : run0 table 1 ⟨0,[],[]⟩ = some (family 0) := rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 1 cost entry _ _ m hm
  · intro n; unfold cost sectionCost; omega
  · intro n; simpa only [family,cost,orbit] using section_return (orbit n).1 (orbit n).2
#print axioms scan
#print axioms section_return
#print axioms never
end BB6.Agent32Raw30Gap1167
