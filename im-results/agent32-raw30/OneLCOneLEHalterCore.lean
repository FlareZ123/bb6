import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw30Halter
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def bits (b : Bool) (n : Nat) : List Bool := rep [b] n
abbrev O := bits true

theorem bits_add (b : Bool) (n m : Nat) :
    bits b (n+m) = bits b n ++ bits b m := by
  induction n with
  | zero => simp [bits,rep]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    change b::bits b (n+m) = (b::bits b n) ++ bits b m
    rw [ih]
    rfl

theorem eSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,true::L,O n++R⟩ =
      some ⟨4,true::(O n++L),R⟩ := by
  simpa only [bits,List.nil_append,List.cons_append,Nat.one_mul] using
    (sweepR table 4 [true] [] [true] [true] 1 (by intro L R; rfl) n L R)

theorem cSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨2,O n++L,R⟩ = some ⟨2,L,O n++R⟩ := by
  simpa only [bits,List.nil_append,Nat.one_mul] using
    (sweepL table 2 [] [] [true] [true] 1 (by intro L R; rfl) n L R)

theorem transfer (k : Nat) (L R : List Bool) :
    run0 table (2*k+11) ⟨0,false::L,O (k+4)++false::R⟩ =
      some ⟨0,false::true::L,O (k+2)++false::true::R⟩ := by
  let X := false::false::true::L
  have h0 : run0 table 3 ⟨0,false::L,O (k+4)++false::R⟩ =
      some ⟨4,true::X,O (k+1)++false::R⟩ := by rfl
  have h1 := eSweep (k+1) X (false::R)
  have h2 : run0 table 3 ⟨4,true::(O (k+1)++X),false::R⟩ =
      some ⟨2,O (k+1)++X,false::true::R⟩ := by rfl
  have h3 := cSweep (k+1) X (false::true::R)
  have h4 : run0 table 3 ⟨2,X,O (k+1)++false::true::R⟩ =
      some ⟨0,false::true::L,O (k+2)++false::true::R⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have hc : 3+(k+1)+3+(k+1)+3=2*k+11 := by omega
  rw [hc] at H
  exact H

/-- t transfers, leaving an active run of k+2 ones. -/
theorem transferMany (t k : Nat) (L R : List Bool) :
    run0 table (t*(2*k+2*t+9))
      ⟨0,false::L,O (2*t+k+2)++false::R⟩ =
      some ⟨0,false::(O t++L),O (k+2)++false::(O t++R)⟩ := by
  induction t generalizing L R with
  | zero => simp [bits,rep,run0]
  | succ t ih =>
    have h := transfer (2*t+k) L R
    have h2 := ih (true::L) (true::R)
    have H := join0 h h2
    have hi : 2*(t+1)+k+2=2*t+k+4 := by omega
    have hb (S : List Bool) : O t++true::S=O (t+1)++S := by
      change bits true t ++ (bits true 1 ++ S) = bits true (t+1) ++ S
      rw [bits_add true t 1,List.append_assoc]
    have hc : (t+1)*(2*k+2*(t+1)+9) =
        2*(2*t+k)+11+t*(2*k+2*t+9) := by
      rw [Nat.add_mul,show 2*k+2*(t+1)+9=(2*k+2*t+9)+2 by omega,
        Nat.mul_add,Nat.one_mul]
      omega
    rw [hi,hc]
    simpa only [hb] using H

theorem evenRule (L R : List Bool) :
    run0 table 4 ⟨0,false::L,[true,true,false]++R⟩ =
      some ⟨0,[false,false,true]++L,true::R⟩ := by rfl

theorem oddRule (L R : List Bool) :
    run0 table 15 ⟨0,false::L,[true,true,true,false]++R⟩ =
      some ⟨2,L,[false,true,true,true,true]++R⟩ := by rfl

theorem cPositive (k : Nat) (L R : List Bool) :
    run0 table (k+4) ⟨2,O (k+1)++false::L,R⟩ =
      some ⟨0,L,O (k+2)++R⟩ := by
  have h := cSweep (k+1) (false::L) R
  have h2 : run0 table 3 ⟨2,false::L,O (k+1)++R⟩ =
      some ⟨0,L,O (k+2)++R⟩ := by rfl
  have H := join0 h h2
  rw [show k+1+3=k+4 by omega] at H
  exact H

theorem cMerge (b : Nat) (L R : List Bool) :
    run0 table (b+8) ⟨2,false::(O b++false::L),false::R⟩ =
      some ⟨0,L,O (b+3)++R⟩ := by
  have h : run0 table 3 ⟨2,false::(O b++false::L),false::R⟩ =
      some ⟨2,O (b+2)++false::L,R⟩ := by rfl
  have h2 := cSweep (b+2) (false::L) R
  have h3 : run0 table 3 ⟨2,false::L,O (b+2)++R⟩ =
      some ⟨0,L,O (b+3)++R⟩ := by rfl
  have H := join0 (join0 h h2) h3
  rw [show 3+(b+2)+3=b+8 by omega] at H
  exact H

theorem clearRule (L R : List Bool) :
    run0 table 1 ⟨0,true::L,R⟩ = some ⟨2,L,false::R⟩ := by rfl

theorem queryRule (L R : List Bool) :
    run0 table 2 ⟨0,false::L,[true,false]++R⟩ =
      some ⟨5,[false,false,true]++L,R⟩ := by rfl

#print axioms transferMany
#print axioms cPositive
#print axioms cMerge
end BB6.Agent50Raw30Halter
