import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RA.M2331
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal 1RB1RE_1RC0LE_0RD---_1LD0RE_1LF0RA_0LB1LE.
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev alt := [false,true]
abbrev pair := [true,true]
abbrev triple := [true,true,true]

theorem setup (L : List Bool) : run0 table 13 ⟨0,[false,false,true]++L,[]⟩ =
    some ⟨4,alt++L,[false,false,true,true,true]⟩ := by rfl

theorem leftOne (L R : List Bool) : run0 table 2 ⟨4,alt++L,R⟩ =
    some ⟨4,L,pair++R⟩ := by rfl

theorem turnLeft (L R : List Bool) : run0 table 2 ⟨4,[false,false,false]++L,R⟩ =
    some ⟨1,false::L,alt++R⟩ := by rfl

def boundary (n : Nat) (L R : List Bool) : Z0 :=
  ⟨1,false::L,[false,true,true,true]++rep pair n++R⟩

theorem start (L : List Bool) (n : Nat) :
    run0 table (2*n+17) ⟨0,[false,false,true]++rep alt n++[false,false,false]++L,[]⟩ =
      some (boundary n L [false,false,true,true,true]) := by
  have h := setup (rep alt n++[false,false,false]++L)
  have g := sweepL table 4 [] [] alt pair 2 leftOne (n+1) ([false,false,false]++L) [false,false,true,true,true]
  have g' : run0 table (2*(n+1)) ⟨4,alt++rep alt n++[false,false,false]++L,[false,false,true,true,true]⟩ =
      some ⟨4,[false,false,false]++L,rep pair (n+1)++[false,false,true,true,true]⟩ := by
    simpa only [rep,List.nil_append,List.append_assoc] using g
  have H := join0 (join0 h (by simpa only [List.append_assoc] using g')) (turnLeft L (rep pair (n+1)++[false,false,true,true,true]))
  rw [show 13+2*(n+1)+2=2*n+17 by omega] at H
  simpa only [boundary,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem beginRight (L R : List Bool) : run0 table 4
    ⟨1,false::L,[false,true,true,true]++R⟩ =
    some ⟨0,[true,false,false,false,true]++L,R⟩ := by rfl

theorem rightOne (L R : List Bool) : run0 table 2
    ⟨0,true::L,pair++R⟩ = some ⟨0,true::(alt++L),R⟩ := by rfl

theorem turnRight (L R : List Bool) : run0 table 1
    ⟨0,true::L,false::R⟩ = some ⟨4,alt++L,R⟩ := by rfl

theorem closeLeft (L R : List Bool) : run0 table 2
    ⟨4,[false,false,false,true]++L,R⟩ =
    some ⟨1,false::true::L,alt++R⟩ := by rfl

/-- One zero separator is consumed, depositing one additional one on the left. -/
theorem consumeZero (n : Nat) (L R : List Bool) :
    run0 table (4*n+9) (boundary n L (false::R)) = some (boundary n (true::L) R) := by
  have h := beginRight L (rep pair n++false::R)
  have g := sweepR table 0 [true] [] pair alt 2 rightOne n ([false,false,false,true]++L) (false::R)
  have g' : run0 table (2*n) ⟨0,[true,false,false,false,true]++L,rep pair n++false::R⟩ =
      some ⟨0,true::(rep alt n++[false,false,false,true]++L),false::R⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using g
  have h1 := join0 (join0 h g') (turnRight (rep alt n++[false,false,false,true]++L) R)
  have h2 := sweepL table 4 [] [] alt pair 2 leftOne (n+1) ([false,false,false,true]++L) R
  have h2' : run0 table (2*(n+1)) ⟨4,alt++rep alt n++[false,false,false,true]++L,R⟩ =
      some ⟨4,[false,false,false,true]++L,rep pair (n+1)++R⟩ := by
    simpa only [rep,List.nil_append,List.append_assoc] using h2
  have H := join0 (join0 h1 (by simpa only [List.append_assoc] using h2')) (closeLeft L (rep pair (n+1)++R))
  rw [show 4+2*n+1+2*(n+1)+2=4*n+9 by omega] at H
  simpa only [boundary,rep,List.append_assoc,List.nil_append,List.cons_append] using H

theorem finish (L : List Bool) : run0 table 2 ⟨0,true::L,[true]⟩ =
    some ⟨0,[false,false,true]++L,[]⟩ := by rfl

/-- Without a separator the scan reaches the blank boundary and returns to A. -/
theorem finishSection (n : Nat) (L : List Bool) :
    run0 table (2*n+8) (boundary n L triple) =
      some ⟨0,[false,false,true]++rep alt (n+1)++[false,false,false,true]++L,[]⟩ := by
  have h := beginRight L (rep pair n++triple)
  have he : rep pair n++triple = rep pair (n+1)++[true] := by
    change rep pair n ++ (pair ++ [true]) = (pair ++ rep pair n) ++ [true]
    rw [← List.append_assoc, rep_snoc]
  rw [he] at h
  have g := sweepR table 0 [true] [] pair alt 2 rightOne (n+1) ([false,false,false,true]++L) [true]
  have g' : run0 table (2*(n+1)) ⟨0,[true,false,false,false,true]++L,rep pair (n+1)++[true]⟩ =
      some ⟨0,true::(rep alt (n+1)++[false,false,false,true]++L),[true]⟩ := by
    simpa only [List.nil_append,List.append_assoc,List.cons_append] using g
  have H := join0 (join0 h g') (finish (rep alt (n+1)++[false,false,false,true]++L))
  rw [show 4+2*(n+1)+2=2*n+8 by omega] at H
  simpa only [boundary,List.append_assoc,he] using H

def family (n : Nat) : Z0 := ⟨0,[false,false,true]++rep alt n++[false,false,false]++rep triple (n+1),[]⟩

theorem entry : run0 table 31 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (12*n+43) (family n) = some (family (n+1)) := by
  let L := rep triple (n+1)
  have h := start L n
  have h1 := consumeZero n L [false,true,true,true]
  have h2 := consumeZero n (true::L) triple
  have h3 := finishSection n (true::true::L)
  have H := join0 (join0 (join0 h h1) h2) h3
  rw [show 2*n+17+(4*n+9)+(4*n+9)+(2*n+8)=12*n+43 by omega] at H
  simpa only [family,L,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 31 (fun n => 12*n+43) entry (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RA.M2331
