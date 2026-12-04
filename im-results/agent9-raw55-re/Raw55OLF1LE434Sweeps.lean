import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF1LE434
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none

def tri : List Bool := [true,true,true]
def packet : List Bool := [true,false,false]
def endPacket : List Bool := [true,false,true]
def six : List Bool := [true,true,true,true,true,true]
def four : List Bool := [true,true,true,true]
def paired : List Bool := [true,false,true,true,false,true,true]

theorem enter (L : List Bool) :
    run0 table 7 ⟨1,false::L,[]⟩ = some ⟨4,L,endPacket⟩ := by rfl

theorem gather (L R : List Bool) :
    run0 table 5 ⟨4,tri++L,R⟩ = some ⟨4,L,packet++R⟩ := by rfl

theorem pairCap (L R : List Bool) :
    run0 table 10 ⟨4,paired++L,R⟩ = some ⟨1,false::(six++L),R⟩ := by rfl

theorem returnPacket (L R : List Bool) :
    run0 table 3 ⟨1,false::L,packet++R⟩ = some ⟨1,false::(tri++L),R⟩ := by rfl

theorem endCap (L : List Bool) :
    run0 table 6 ⟨1,false::L,endPacket⟩ = some ⟨1,false::(four++L),[]⟩ := by rfl

/-- Arbitrary-tail exact return: remove two 011 packets after a run of
    3*k+1 ones, increasing that run to 3*k+10. This is a local macro,
    not an all-completion nonhalting proof. -/
theorem pairReturn (k : Nat) (L : List Bool) :
    run0 table (23+8*k) ⟨1,false::(rep tri k++paired++L),[]⟩ =
      some ⟨1,false::(four++rep tri k++six++L),[]⟩ := by
  have a := enter (rep tri k++paired++L)
  have b : run0 table (5*k) ⟨4,rep tri k++paired++L,endPacket⟩ =
      some ⟨4,paired++L,rep packet k++endPacket⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepL table 4 [] [] tri packet 5 (gather) k (paired++L) endPacket
  have c := pairCap L (rep packet k++endPacket)
  have d : run0 table (3*k) ⟨1,false::(six++L),rep packet k++endPacket⟩ =
      some ⟨1,false::(rep tri k++six++L),endPacket⟩ := by
    simpa only [List.nil_append,List.singleton_append,List.cons_append,List.append_assoc] using
      sweepR table 1 [false] [] packet tri 3 (returnPacket) k (six++L) endPacket
  have e := endCap (rep tri k++six++L)
  have h := join0 (join0 (join0 (join0 a b) c) d) e
  rw [show 23+8*k = 7+5*k+10+3*k+6 by omega]
  simpa only [List.append_assoc] using h


def two : List Bool := [true,true]
def five : List Bool := [true,true,true,true,true]
def dframe : List Bool := [true,false]
def rotated : List Bool := [false,false,true]
def doutput : List Bool := [true,true,false]

theorem dstep (L R : List Bool) :
    run0 table 5 ⟨3,dframe++L,rotated++R⟩ =
      some ⟨3,dframe++doutput++L,R⟩ := by rfl

theorem dend (L : List Bool) :
    run0 table 6 ⟨3,dframe++L,[false,true]⟩ =
      some ⟨1,false::(four++false::L),[]⟩ := by rfl

theorem dreturn (k : Nat) (L : List Bool) :
    run0 table (5*k+6) ⟨3,dframe++L,rep rotated k++[false,true]⟩ =
      some ⟨1,false::(four++false::(rep doutput k++L)),[]⟩ := by
  have a : run0 table (5*k) ⟨3,dframe++L,rep rotated k++[false,true]⟩ =
      some ⟨3,dframe++(rep doutput k++L),[false,true]⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepR table 3 dframe [] rotated doutput 5 dstep k L [false,true]
  exact join0 a (dend (rep doutput k++L))



def seven : List Bool := [true,true,true,true,true,true,true]

theorem ejoin (L R : List Bool) :
    run0 table 10 ⟨4,[true,true,false,true,true]++L,[true,false,false,true]++R⟩ =
      some ⟨3,dframe++seven++L,R⟩ := by rfl

theorem rotatePackets (k : Nat) :
    rep packet k++endPacket = true::(rep rotated k++[false,true]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,rep,← List.append_assoc,ih]
    rfl

/-- A run of 3*(k+1)+2 ones followed by 011 is transformed into
    four leading ones and k+1 packets, before seven ones and the old tail
    (the last packet includes the first two of those seven ones). -/
theorem onePacketReturn (k : Nat) (L : List Bool) :
    run0 table (28+10*k)
      ⟨1,false::(rep tri (k+1)++[true,true,false,true,true]++L),[]⟩ =
      some ⟨1,false::(four++false::(rep doutput k++seven++L)),[]⟩ := by
  have a := enter (rep tri (k+1)++[true,true,false,true,true]++L)
  have b : run0 table (5*(k+1))
      ⟨4,rep tri (k+1)++[true,true,false,true,true]++L,endPacket⟩ =
      some ⟨4,[true,true,false,true,true]++L,rep packet (k+1)++endPacket⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepL table 4 [] [] tri packet 5 gather (k+1) ([true,true,false,true,true]++L) endPacket
  have e : run0 table 10
      ⟨4,[true,true,false,true,true]++L,rep packet (k+1)++endPacket⟩ =
      some ⟨3,dframe++(seven++L),rep rotated k++[false,true]⟩ := by
    have hh := ejoin L (rep rotated k++[false,true])
    rw [rep, List.append_assoc, rotatePackets]
    simpa only [List.append_assoc] using hh
  have z := join0 (join0 (join0 a b) e) (dreturn k (seven++L))
  rw [show 28+10*k = 7+5*(k+1)+10+(5*k+6) by omega]
  simpa only [List.append_assoc] using z

theorem bsecond (L R : List Bool) :
    run0 table 4 ⟨4,[true,false,true,true]++L,R⟩ =
      some ⟨1,L,[true,false,true,false]++R⟩ := by rfl

theorem bgather (L R : List Bool) :
    run0 table 5 ⟨1,tri++L,true::R⟩ =
      some ⟨1,L,true::([false,true,false]++R)⟩ := by rfl

#print axioms onePacketReturn
#print axioms pairReturn
#print axioms dreturn
end BB6.Agent9Raw55OLF1LE434
