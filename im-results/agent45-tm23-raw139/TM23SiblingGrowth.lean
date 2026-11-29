import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent45TM23SiblingGrowth
open BB6Coverage BB6Coverage.Agent31Pump

/-- `long = true` is A1=1LD; `false` is A1=1LF. E0 stays undefined. -/
def table (long : Bool) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,if long then 3 else 5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,1⟩)
  | 2, false => some (some ⟨true,false,3⟩)
  | 2, true => some (some ⟨true,true,1⟩)
  | 3, false => some (some ⟨false,false,0⟩)
  | 3, true => some (some ⟨false,false,4⟩)
  | 4, true => some (some ⟨true,false,5⟩)
  | 5, false => some (some ⟨true,false,0⟩)
  | 5, true => some (some ⟨true,false,2⟩)
  | _, _ => none

private def F : List Bool := [true,true]
private def Q : List Bool := [false,true]
private def U : List Bool := [true,true,false,false]
private def P (long : Bool) : List Bool := if long then [false,true,true,true,false,true] else [true,true,false,true]
private def O (long : Bool) : List Bool := if long then [false,false,true,true,true,true] else [false,false,true,true]
private def W (long : Bool) : List Bool := if long then [true,true,true,true,false,false] else U
private def S : List Bool := [false,false,true]
private def T : List Bool := [true,true,true,true,true]
private def endbit : List Bool := [true]

/-- Move a constant frame past any number of repeated packets. -/
private theorem frame (a b c : List Bool) (h : a++b=c++a) (n : Nat) :
    a++rep b n = rep c n++a := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, ← List.append_assoc a b, h, List.append_assoc, ih]

private theorem rightPacket (long : Bool) (L R : List Bool) :
    run0 (table long) (if long then 6 else 4) ⟨2,F++L,P long++R⟩ =
      some ⟨2,F++O long++L,R⟩ := by cases long <;> rfl

private theorem edgeTurn (long : Bool) (L : List Bool) :
    run0 (table long) 8 ⟨2,U++L,[]⟩ =
      some ⟨0,L,if long then P true else Q++P false⟩ := by
  cases long <;> rfl

private theorem rightLongStart (R : List Bool) :
    run0 (table true) 8 ⟨0,[],Q++P true++R⟩ = some ⟨2,F++[false,false,true,true,true,true,true],R⟩ := by rfl

private theorem rightShortStart (R : List Bool) :
    run0 (table false) 4 ⟨0,[],P false++R⟩ = some ⟨2,F++S,R⟩ := by rfl

private theorem leftShortPacket (L R : List Bool) :
    run0 (table false) 4 ⟨0,U++L,Q++R⟩ = some ⟨0,L,Q++P false++R⟩ := by rfl

private theorem shortFinish (R : List Bool) :
    run0 (table false) 2 ⟨0,endbit,Q++R⟩ = some ⟨0,[],P false++R⟩ := by rfl

private theorem leftLongPacket (L R : List Bool) :
    run0 (table true) 6 ⟨0,W true++L,R⟩ = some ⟨0,L,P true++R⟩ := by rfl

private theorem middleLong (R : List Bool) :
    run0 (table true) 8 ⟨0,T,R⟩ = some ⟨2,F++S,R⟩ := by rfl

private theorem longFinish (R : List Bool) :
    run0 (table true) 2 ⟨0,endbit,R⟩ = some ⟨0,[],Q++R⟩ := by rfl

/-- Physical right tape from the left blank, one additional packet per round. -/
def phase (long : Bool) (n : Nat) : Z0 :=
  ⟨0,[],(if long then Q else [])++rep (P long) (n+1)⟩

theorem entryShort : run0 (table false) 6 ⟨0,[],[]⟩ = some (phase false 0) := by rfl

theorem entryLong : run0 (table true) 20 ⟨0,[],[]⟩ = some (phase true 0) := by rfl

private def Zeros : List Bool := [false,false]
private def longS : List Bool := Zeros++T

private theorem shape (long : Bool) (n : Nat) (tail : List Bool) :
    F++rep (O long) n++(Zeros++tail) = U++rep (W long) n++tail := by
  have h := frame Zeros (W long) (O long) (by cases long <;> rfl) n
  calc
    _ = F++(rep (O long) n++Zeros)++tail := by simp only [List.append_assoc]
    _ = F++(Zeros++rep (W long) n)++tail := by rw [← h]
    _ = _ := by rw [← List.append_assoc F Zeros, show F++Zeros=U by rfl]

private theorem repNext (p : List Bool) (n : Nat) : rep p n++p=rep p (n+1) := by
  rw [rep_snoc]; rfl

theorem growthShort (n : Nat) :
    run0 (table false) (8*n+14) (phase false n) = some (phase false (n+1)) := by
  have h1 : run0 (table false) 4 (phase false n) = some ⟨2,F++S,rep (P false) n⟩ := by
    exact rightShortStart _
  have h2 : run0 (table false) (4*n) ⟨2,F++S,rep (P false) n⟩ =
      some ⟨2,F++rep (O false) n++S,[]⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepR (table false) 2 F [] (P false) (O false) 4 (rightPacket false) n S []
  have h3 : run0 (table false) 8 ⟨2,F++rep (O false) n++S,[]⟩ =
      some ⟨0,rep U n++endbit,Q++P false⟩ := by
    rw [show F++rep (O false) n++S=U++rep U n++endbit from shape false n endbit]
    exact edgeTurn false (rep U n++endbit)
  have h4 : run0 (table false) (4*n) ⟨0,rep U n++endbit,Q++P false⟩ =
      some ⟨0,endbit,Q++rep (P false) (n+1)⟩ := by
    simpa only [List.nil_append,List.append_assoc,← List.append_assoc (rep (P false) n),repNext] using
      sweepL (table false) 0 [] Q U (P false) 4 (leftShortPacket) n endbit (P false)
  have h5 : run0 (table false) 2 ⟨0,endbit,Q++rep (P false) (n+1)⟩ = some (phase false (n+1)) :=
    shortFinish _
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [show 4+4*n+8+4*n+2=8*n+14 by omega] using H

theorem growthLong (n : Nat) :
    run0 (table true) (24*n+46) (phase true n) = some (phase true (n+1)) := by
  have h1 : run0 (table true) 8 (phase true n) = some ⟨2,F++longS,rep (P true) n⟩ := by
    change run0 (table true) 8 ⟨0,[],Q++(P true++rep (P true) n)⟩ = _
    rw [show longS = [false,false,true,true,true,true,true] by rfl]
    simpa only [List.append_assoc] using rightLongStart (rep (P true) n)
  have h2 : run0 (table true) (6*n) ⟨2,F++longS,rep (P true) n⟩ =
      some ⟨2,F++rep (O true) n++longS,[]⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepR (table true) 2 F [] (P true) (O true) 6 (rightPacket true) n longS []
  have h3 : run0 (table true) 8 ⟨2,F++rep (O true) n++longS,[]⟩ =
      some ⟨0,rep (W true) n++T,P true⟩ := by
    rw [show F++rep (O true) n++longS=U++rep (W true) n++T from shape true n T]
    exact edgeTurn true (rep (W true) n++T)
  have h4 : run0 (table true) (6*n) ⟨0,rep (W true) n++T,P true⟩ =
      some ⟨0,T,rep (P true) (n+1)⟩ := by
    simpa only [List.nil_append,repNext] using
      sweepL (table true) 0 [] [] (W true) (P true) 6 leftLongPacket n T (P true)
  have h5 : run0 (table true) 8 ⟨0,T,rep (P true) (n+1)⟩ =
      some ⟨2,F++S,rep (P true) (n+1)⟩ := middleLong _
  have h6 : run0 (table true) (6*(n+1)) ⟨2,F++S,rep (P true) (n+1)⟩ =
      some ⟨2,F++rep (O true) (n+1)++S,[]⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepR (table true) 2 F [] (P true) (O true) 6 (rightPacket true) (n+1) S []
  have h7 : run0 (table true) 8 ⟨2,F++rep (O true) (n+1)++S,[]⟩ =
      some ⟨0,rep (W true) (n+1)++endbit,P true⟩ := by
    rw [show F++rep (O true) (n+1)++S=U++rep (W true) (n+1)++endbit from shape true (n+1) endbit]
    exact edgeTurn true (rep (W true) (n+1)++endbit)
  have h8 : run0 (table true) (6*(n+1)) ⟨0,rep (W true) (n+1)++endbit,P true⟩ =
      some ⟨0,endbit,rep (P true) (n+2)⟩ := by
    simpa only [List.nil_append,repNext] using
      sweepL (table true) 0 [] [] (W true) (P true) 6 leftLongPacket (n+1) endbit (P true)
  have h9 : run0 (table true) 2 ⟨0,endbit,rep (P true) (n+2)⟩ = some (phase true (n+1)) :=
    longFinish _
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9
  simpa only [show 8+6*n+8+6*n+8+6*(n+1)+8+6*(n+1)+2=24*n+46 by omega] using H

theorem never (long : Bool) (m : Machine) (hm : compatible (table long) m) : NeverHalts m := by
  cases long
  · exact never_of_growth (table false) (phase false) 6 (fun n => 8*n+14)
      entryShort (fun n => by omega) growthShort m hm
  · exact never_of_growth (table true) (phase true) 20 (fun n => 24*n+46)
      entryLong (fun n => by omega) growthLong m hm

#print axioms entryShort
#print axioms entryLong
#print axioms growthShort
#print axioms growthLong
#print axioms never
end BB6.Agent45TM23SiblingGrowth
