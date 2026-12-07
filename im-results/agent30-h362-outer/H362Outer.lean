import SweepPumping
set_option maxHeartbeats 0
namespace BB6.Agent30H362
open BB6Coverage Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

abbrev Bits := List Bool
def D0 (L R : Bits) : Z0 := ⟨3,false::L,R⟩
def D1 (L R : Bits) : Z0 := ⟨3,true::L,R⟩
def B0 (L R : Bits) : Z0 := ⟨1,false::L,R⟩
def p (n : Nat) : Bits := rep [true,false] n
def q (n : Nat) : Bits := rep [false,true] n
def o (n : Nat) : Bits := rep [true,true] n

theorem entry : run0 table 3 ⟨0,[],[]⟩ = some (D0 [false,true,true] []) := rfl
theorem d0Pair (L R : Bits) : run0 table 2 (D0 (true::false::L) R) =
    some (D0 L (false::true::R)) := rfl
theorem d0Triple (L R : Bits) : run0 table 3 (D0 (false::true::false::L) R) =
    some (D0 L (false::false::true::R)) := rfl
theorem d0Ones (L R : Bits) : run0 table 2 (D0 (true::true::L) R) =
    some (D1 L (false::true::R)) := rfl
theorem d0ZeroOnes (L R : Bits) : run0 table 3 (D0 (false::true::true::L) R) =
    some (D1 L (false::false::true::R)) := rfl
theorem d1Pair (L R : Bits) : run0 table 2 (D1 L (false::true::R)) =
    some (D1 (true::false::L) R) := rfl
theorem d1Zeros (L R : Bits) : run0 table 2 (D1 L (false::false::R)) =
    some (D0 (true::false::L) R) := rfl
theorem d1Blank (L : Bits) : run0 table 2 (D1 L []) =
    some (D0 (true::false::L) []) := rfl
theorem d1ToB (L R : Bits) : run0 table 2 (D1 L (true::false::R)) =
    some (B0 (false::false::L) R) := rfl
theorem b0Pair (L R : Bits) : run0 table 4 (B0 L (true::false::R)) =
    some (B0 (true::true::L) R) := rfl
theorem b0OneBlank (L : Bits) : run0 table 6 (B0 L [true]) =
    some (D0 (false::true::true::true::L) []) := rfl
theorem d1Hole (L R : Bits) : run0 table 3 (D1 L (true::true::R)) = none := rfl

theorem rot (w : Bits) (n : Nat) : rep w n ++ w = w ++ rep w n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]

theorem pSucc (n : Nat) : p (n+1) = [true,false] ++ p n := rfl
theorem qSucc (n : Nat) : q (n+1) = [false,true] ++ q n := rfl
theorem oSucc (n : Nat) : o (n+1) = [true,true] ++ o n := rfl

theorem pSnoc (n : Nat) (L : Bits) : p n ++ true::false::L = p (n+1) ++ L := by
  change rep [true,false] n ++ ([true,false] ++ L) = ([true,false] ++ rep [true,false] n) ++ L
  rw [← List.append_assoc,rot]
theorem qSnoc (n : Nat) (L : Bits) : q n ++ false::true::L = q (n+1) ++ L := by
  change rep [false,true] n ++ ([false,true] ++ L) = ([false,true] ++ rep [false,true] n) ++ L
  rw [← List.append_assoc,rot]
theorem oSnoc (n : Nat) (L : Bits) : o n ++ true::true::L = o (n+1) ++ L := by
  change rep [true,true] n ++ ([true,true] ++ L) = ([true,true] ++ rep [true,true] n) ++ L
  rw [← List.append_assoc,rot]

theorem d0Sweep (n : Nat) (L R : Bits) :
    run0 table (2*n) (D0 (p n ++ L) R) = some (D0 L (q n ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (d0Pair (p n ++ L) R) (ih (false::true::R))
    rw [qSnoc,show 2+2*n=2*(n+1) by omega] at H
    exact H

theorem d1Sweep (n : Nat) (L R : Bits) :
    run0 table (2*n) (D1 L (q n ++ R)) = some (D1 (p n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have H := join0 (d1Pair L (q n ++ R)) (ih (true::false::L))
    rw [pSnoc,show 2+2*n=2*(n+1) by omega] at H
    exact H

theorem b0Sweep (n : Nat) (L R : Bits) :
    run0 table (4*n) (B0 L (p n ++ R)) = some (B0 (o n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have H := join0 (b0Pair L (p n ++ R)) (ih (true::true::L))
    rw [oSnoc,show 4+4*n=4*(n+1) by omega] at H
    exact H

theorem shift (n : Nat) (R : Bits) : true::(q n ++ R) = p n ++ true::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pSucc,qSucc,List.cons_append,List.nil_append]
    rw [ih]

/-- At the authentic empty-right D0 frontier, reduce any unary run by two,
    retaining its arbitrary remaining tail and adding two alternating pairs. -/
theorem ordinary (a : Nat) (T : Bits) :
    run0 table (4*a+6) (D0 (p a ++ true::true::T) []) =
      some (D0 (p (a+2) ++ T) []) := by
  have h1 := d0Sweep a (true::true::T) []
  have h2 := d0Ones T (q a ++ [])
  have h12 := join0 h1 h2
  have h3 := d1Sweep (a+1) T []
  change run0 table (2*a+2) (D0 (p a ++ true::true::T) []) =
    some (D1 T (q (a+1) ++ [])) at h12
  have h4 := d1Blank (p (a+1) ++ T)
  have H := join0 (join0 h12 h3) h4
  rw [show 2*a+2+2*(a+1)+2=4*a+6 by omega] at H
  exact H

/-- Exact D0 sweep of an extra leading zero followed by alternating pairs and
    two ones; the right output ends in one 001 token. -/
theorem zeroLead (c : Nat) (T R : Bits) :
    run0 table (2*c+3) (D0 (false::(p c ++ true::true::T)) R) =
      some (D1 T (q c ++ false::false::true::R)) := by
  cases c with
  | zero => exact d0ZeroOnes T R
  | succ c =>
    have h1 := d0Triple (p c ++ true::true::T) R
    have h2 := d0Sweep c (true::true::T) (false::false::true::R)
    have h3 := d0Ones T (q c ++ false::false::true::R)
    have H := join0 (join0 h1 h2) h3
    rw [show 3+2*c+2=2*(c+1)+3 by omega] at H
    exact H

/-- Carry through an exhausted odd unary block and a following block with at least
    four ones. This is a new counted outer-frontier rule, independent of the
    arbitrary farther-left word T. -/
theorem carry (a c : Nat) (T : Bits) :
    run0 table (6*a+8*c+23)
      (D0 (p a ++ true::false::false::(p c ++ true::true::true::true::T)) []) =
      some (D0 (false::true::true::true::(o a ++ false::false::(p (c+2) ++ T))) []) := by
  have h1 := d0Sweep a (true::false::false::(p c ++ true::true::true::true::T)) []
  have h2 := d0Pair (false::(p c ++ true::true::true::true::T)) (q a ++ [])
  have h12 := join0 h1 h2
  change run0 table (2*a+2) (D0 (p a ++ true::false::false::(p c ++ true::true::true::true::T)) []) =
    some (D0 (false::(p c ++ true::true::true::true::T)) (q (a+1) ++ [])) at h12
  have h3 := zeroLead c (true::true::T) (q (a+1) ++ [])
  have h4 := d1Sweep c (true::true::T) (false::false::true::(q (a+1) ++ []))
  have h5 := d1Zeros (p c ++ true::true::T) (true::(q (a+1) ++ []))
  have h345 := join0 (join0 h3 h4) h5
  change run0 table (2*c+3+2*c+2) (D0 (false::(p c ++ true::true::true::true::T)) (q (a+1) ++ [])) =
    some (D0 (p (c+1) ++ true::true::T) (true::(q (a+1) ++ []))) at h345
  have h6 := d0Sweep (c+1) (true::true::T) (true::(q (a+1) ++ []))
  have h7 := d0Ones T (q (c+1) ++ true::(q (a+1) ++ []))
  have h67 := join0 h6 h7
  change run0 table (2*(c+1)+2)
    (D0 (p (c+1) ++ true::true::T) (true::(q (a+1) ++ []))) =
    some (D1 T (q (c+2) ++ true::(q (a+1) ++ []))) at h67
  have h8 := d1Sweep (c+2) T (true::(q (a+1) ++ []))
  have h9 := d1ToB (p (c+2) ++ T) (true::(q a ++ []))
  have h89 := join0 h8 h9
  have eq : true::(q a ++ []) = p a ++ [true] := shift a []
  rw [eq] at h89
  have h10 := b0Sweep a (false::false::(p (c+2) ++ T)) [true]
  have h11 := b0OneBlank (o a ++ false::false::(p (c+2) ++ T))
  have H := join0 (join0 (join0 (join0 (join0 h12 h345) h67) h89) h10) h11
  rw [show 2*a+2+(2*c+3+2*c+2)+(2*(c+1)+2)+(2*(c+2)+2)+4*a+6=6*a+8*c+23 by omega] at H
  exact H

theorem b0ZeroOne (L R : Bits) : run0 table 2 (B0 L (false::true::R)) =
    some (D1 (false::true::L) R) := rfl
theorem d1OneBlank (L : Bits) : run0 table 4 (D1 L [true]) =
    some (D0 (false::true::false::false::L) []) := rfl
theorem d0TwoZeros (L R : Bits) : run0 table 3 (D0 (false::false::L) R) =
    some (B0 (true::L) (true::R)) := rfl

/-- Long-run carry transducer; right context R is arbitrary. -/
theorem bridge (c : Nat) (T R : Bits) :
    run0 table (8*c+13) (D0 (false::(p c ++ true::true::true::true::T)) R) =
      some (D1 (p (c+2) ++ T) (true::R)) := by
  have h1 := zeroLead c (true::true::T) R
  have h2 := d1Sweep c (true::true::T) (false::false::true::R)
  have h3 := d1Zeros (p c ++ true::true::T) (true::R)
  have h123 := join0 (join0 h1 h2) h3
  change run0 table (2*c+3+2*c+2) (D0 (false::(p c ++ true::true::true::true::T)) R) =
    some (D0 (p (c+1) ++ true::true::T) (true::R)) at h123
  have h4 := d0Sweep (c+1) (true::true::T) (true::R)
  have h5 := d0Ones T (q (c+1) ++ true::R)
  have h45 := join0 h4 h5
  change run0 table (2*(c+1)+2) (D0 (p (c+1) ++ true::true::T) (true::R)) =
    some (D1 T (q (c+2) ++ true::R)) at h45
  have H := join0 (join0 h123 h45) (d1Sweep (c+2) T (true::R))
  rw [show 2*c+3+2*c+2+(2*(c+1)+2)+2*(c+2)=8*c+13 by omega] at H
  exact H

theorem leadingZero (T : Bits) :
    run0 table 17 (D0 (false::true::true::true::true::T) []) =
      some (D0 (false::true::false::false::(p 2 ++ T)) []) := by
  exact join0 (bridge 0 T []) (d1OneBlank (p 2 ++ T))

theorem zeroSingleton (c : Nat) (T : Bits) :
    run0 table (8*c+22)
      (D0 (false::true::false::false::(p c ++ true::true::true::true::T)) []) =
      some (D0 (true::false::false::true::false::false::(p (c+2) ++ T)) []) := by
  have h1 := d0Triple (false::(p c ++ true::true::true::true::T)) []
  have h2 := bridge c T [false,false,true]
  have h3 := d1ToB (p (c+2) ++ T) [false,true]
  have h4 := b0ZeroOne (false::false::(p (c+2) ++ T)) []
  have h5 := d1Blank (false::true::false::false::(p (c+2) ++ T))
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 3+(8*c+13)+2+2+2=8*c+22 by omega] at H
  exact H

theorem doubleSingleton (a c : Nat) (T : Bits) :
    run0 table (4*a+8*c+26)
      (D0 (p a ++ true::false::false::true::false::false::(p c ++ true::true::true::true::T)) []) =
      some (D0 (p (a+1) ++ true::false::false::true::false::false::(p (c+2) ++ T)) []) := by
  have h1 := d0Sweep a (true::false::false::true::false::false::(p c ++ true::true::true::true::T)) []
  have h2 := d0Pair (false::true::false::false::(p c ++ true::true::true::true::T)) (q a ++ [])
  have h12 := join0 h1 h2
  change run0 table (2*a+2)
    (D0 (p a ++ true::false::false::true::false::false::(p c ++ true::true::true::true::T)) []) =
    some (D0 (false::true::false::false::(p c ++ true::true::true::true::T)) (q (a+1) ++ [])) at h12
  have h3 := d0Triple (false::(p c ++ true::true::true::true::T)) (q (a+1) ++ [])
  have h4 := bridge c T (false::false::true::(q (a+1) ++ []))
  have h5 := d1ToB (p (c+2) ++ T) (false::true::(q (a+1) ++ []))
  have h6 := b0ZeroOne (false::false::(p (c+2) ++ T)) (q (a+1) ++ [])
  have h7 := d1Sweep (a+1) (false::true::false::false::(p (c+2) ++ T)) []
  have h8 := d1Blank (p (a+1) ++ false::true::false::false::(p (c+2) ++ T))
  have H := join0 (join0 (join0 (join0 (join0 (join0 h12 h3) h4) h5) h6) h7) h8
  rw [show 2*a+2+3+(8*c+13)+2+2+2*(a+1)+2=4*a+8*c+26 by omega] at H
  change run0 table (4*a+8*c+26)
      (D0 (p a ++ true::false::false::true::false::false::(p c ++ true::true::true::true::T)) []) =
      some (D0 (true::false::(p (a+1) ++ false::true::false::false::(p (c+2) ++ T))) []) at H
  have hr : true::false::(p (a+1) ++ false::true::false::false::(p (c+2) ++ T)) =
      p (a+1) ++ true::false::false::true::false::false::(p (c+2) ++ T) := by
    change p (a+2) ++ false::true::false::false::(p (c+2) ++ T) = _
    rw [← pSnoc]
  rw [hr] at H
  exact H

theorem terminalAlt (a : Nat) :
    run0 table (6*a+15) (D0 (p a ++ [true,false,false,false]) []) =
      some (D0 (false::true::true::true::(o (a+1) ++ [true])) []) := by
  have h1 := d0Sweep a [true,false,false,false] []
  have h2 := d0Pair [false,false] (q a ++ [])
  have h12 := join0 h1 h2
  change run0 table (2*a+2) (D0 (p a ++ [true,false,false,false]) []) =
    some (D0 [false,false] (q (a+1) ++ [])) at h12
  have h3 := d0TwoZeros [] (q (a+1) ++ [])
  have h123 := join0 h12 h3
  rw [shift] at h123
  have h4 := b0Sweep (a+1) [true] [true]
  have h5 := b0OneBlank (o (a+1) ++ [true])
  have H := join0 (join0 h123 h4) h5
  rw [show 2*a+2+3+4*(a+1)+6=6*a+15 by omega] at H
  exact H

#print axioms bridge
#print axioms leadingZero
#print axioms zeroSingleton
#print axioms doubleSingleton
#print axioms terminalAlt
#print axioms entry
#print axioms ordinary
#print axioms carry
#print axioms d1Hole
end BB6.Agent30H362
