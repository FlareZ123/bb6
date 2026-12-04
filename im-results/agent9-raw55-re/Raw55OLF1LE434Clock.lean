
import Raw55OLF1LE434Sweeps
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9Raw55OLF1LE434
open BB6Coverage BB6Coverage.Agent31Pump

def ones (n : Nat) : List Bool := rep [true] n
def u : List Bool := [false,true,true]
def qword : List Bool := [false,true,false]
def B (m : Nat) (L : List Bool) : Z0 := ⟨1,false::(ones m++L),[]⟩
theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,rep,ih,rep,List.append_assoc]
theorem ones_add (a b : Nat) : ones (a+b) = ones a ++ ones b := rep_add [true] a b
theorem ones_tri (k : Nat) : rep tri k = ones (3*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 3*(k+1)=3+3*k by omega,ones_add]
    rfl
theorem rotateOut (k s : Nat) (L : List Bool) :
    false::(rep doutput k++ones (s+2)++L) =
      rep u (k+1)++ones s++L := by
  induction k with
  | zero =>
    rw [show s+2=2+s by omega,ones_add]
    rfl
  | succ k ih =>
    simp only [rep,doutput,u,List.cons_append,List.nil_append,List.append_assoc] at *
    exact congrArg (fun w => false::true::true::w) ih
theorem absorb (m s : Nat) (L : List Bool) :
    B m (ones s++L) = B (m+s) L := by
  simp only [B,ones_add,List.append_assoc]

theorem gatherFrom (k : Nat) (L : List Bool) :
    run0 table (7+5*k) (B (3*k) L) =
      some ⟨4,L,rep packet k++endPacket⟩ := by
  have a := enter (rep tri k++L)
  have b : run0 table (5*k) ⟨4,rep tri k++L,endPacket⟩ =
      some ⟨4,L,rep packet k++endPacket⟩ := by
    simpa only [List.nil_append] using
      sweepL table 4 [] [] tri packet 5 gather k L endPacket
  simpa only [B,ones_tri] using join0 a b
theorem returnAll (k : Nat) (L : List Bool) :
    run0 table (3*k+6) ⟨1,false::L,rep packet k++endPacket⟩ =
      some (B (3*k+4) L) := by
  have a : run0 table (3*k) ⟨1,false::L,rep packet k++endPacket⟩ =
      some ⟨1,false::(rep tri k++L),endPacket⟩ := by
    simpa only [List.nil_append,List.singleton_append,List.cons_append,List.append_assoc] using
      sweepR table 1 [false] [] packet tri 3 returnPacket k L endPacket
  have h := join0 a (endCap (rep tri k++L))
  rw [show 3*k+4=4+3*k by omega, B,ones_add]
  simpa only [ones_tri,List.append_assoc,show four=ones 4 by rfl] using h

theorem pairOnce (k : Nat) (L : List Bool) :
    run0 table (23+8*k) (B (3*k+1) (u++u++L)) =
      some (B (3*(k+3)+1) L) := by
  have h := pairReturn k L
  rw [B,ones_add,←ones_tri]
  rw [show 3*(k+3)+1=4+3*k+6 by omega,B,ones_add,ones_add,←ones_tri]
  simpa only [List.append_assoc,show paired=ones 1++u++u by rfl,show four=ones 4 by rfl,show six=ones 6 by rfl] using h

def pairCost (k n : Nat) : Nat := n*(11+8*k+12*n)
theorem pairCost_succ (k n : Nat) :
    pairCost k (n+1) = (23+8*k)+pairCost (k+3) n := by
  simp only [pairCost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
  omega

theorem pairMany (k n : Nat) (L : List Bool) :
    run0 table (pairCost k n) (B (3*k+1) (rep u (2*n)++L)) =
      some (B (3*(k+3*n)+1) L) := by
  induction n generalizing k with
  | zero => simp [pairCost,rep,run0]
  | succ n ih =>
    have a := pairOnce k (rep u (2*n)++L)
    have h := join0 a (ih (k+3))
    rw [pairCost_succ, show 2*(n+1)=2*n+1+1 by omega,rep,rep]
    rw [show k+3*(n+1)=(k+3)+3*n by omega]
    simpa only [List.append_assoc] using h

theorem onePacket (k : Nat) (L : List Bool) :
    run0 table (28+10*k) (B (3*k+5) (u++L)) =
      some (B 4 (rep u (k+1)++ones 5++L)) := by
  have h := onePacketReturn k L
  rw [B,show 3*k+5=3*(k+1)+2 by omega,ones_add,←ones_tri]
  rw [B]
  change run0 table (28+10*k)
    ⟨1,false::(rep tri (k+1)++[true,true]++(u++L)),[]⟩ =
      some ⟨1,false::(four++(rep u (k+1)++ones 5++L)),[]⟩
  have hrot := rotateOut k 5 L
  rw [←hrot]
  simpa only [List.append_assoc,show [true,true,false,true,true]=[true,true]++u by rfl,show seven=ones (5+2) by rfl] using h

theorem cToD (k : Nat) (L : List Bool) :
    run0 table 1 ⟨2,false::L,rep packet k++endPacket⟩ =
      some ⟨3,dframe++L,rep rotated k++[false,true]⟩ := by
  rw [rotatePackets]
  rfl
theorem cFinish (k s : Nat) (L : List Bool) :
    run0 table (5*k+7) ⟨2,false::(ones (s+2)++L),rep packet k++endPacket⟩ =
      some (B 4 (rep u (k+1)++ones s++L)) := by
  have h := join0 (cToD k (ones (s+2)++L)) (dreturn k (ones (s+2)++L))
  rw [show 5*k+7=1+(5*k+6) by omega]
  rw [B]
  change _ = some (⟨1,false::(four++(rep u (k+1)++ones s++L)),[]⟩ : Z0)
  simpa only [←rotateOut k s L,List.append_assoc] using h

theorem pure0cap (R : List Bool) :
    run0 table 2 ⟨4,[],R⟩ = some ⟨1,[false,true],R⟩ := by rfl
theorem pure0 (k : Nat) :
    run0 table (15+8*k) (B (3*k) []) = some (B (3*k+5) []) := by
  have h := join0 (join0 (gatherFrom k []) (pure0cap (rep packet k++endPacket)))
    (returnAll k [true])
  rw [show 15+8*k=7+5*k+2+(3*k+6) by omega]
  simpa only [show [true]=ones 1++[] by rfl,absorb,
    show 3*k+4+1=3*k+5 by omega] using h

theorem pure1cap (R : List Bool) :
    run0 table 11 ⟨4,[true],packet++R⟩ = some ⟨2,false::ones 6,R⟩ := by rfl
theorem pure2cap (R : List Bool) :
    run0 table 9 ⟨4,[true,true],packet++R⟩ = some ⟨2,false::ones 5,R⟩ := by rfl

theorem pure1 (k : Nat) :
    run0 table (30+10*k) (B (3*(k+1)+1) []) =
      some (B 4 (rep u (k+1)++ones 4)) := by
  have a := gatherFrom (k+1) (ones 1++[])
  rw [←absorb]
  have b := pure1cap (rep packet k++endPacket)
  have ab := join0 a (show run0 table 11
      ⟨4,ones 1++[],rep packet (k+1)++endPacket⟩ =
      some ⟨2,false::ones 6,rep packet k++endPacket⟩ from by
    simpa only [rep,List.append_assoc,show ones 1++[]=[true] by rfl] using b)
  have h := join0 ab (cFinish k 4 [])
  rw [show 30+10*k=7+5*(k+1)+11+(5*k+7) by omega]
  simpa only [List.append_nil] using h

theorem pure2 (k : Nat) :
    run0 table (28+10*k) (B (3*(k+1)+2) []) =
      some (B 4 (rep u (k+1)++ones 3)) := by
  have a := gatherFrom (k+1) (ones 2++[])
  rw [←absorb]
  have b := pure2cap (rep packet k++endPacket)
  have ab := join0 a (show run0 table 9
      ⟨4,ones 2++[],rep packet (k+1)++endPacket⟩ =
      some ⟨2,false::ones 5,rep packet k++endPacket⟩ from by
    simpa only [rep,List.append_assoc,show ones 2++[]=[true,true] by rfl] using b)
  have h := join0 ab (cFinish k 3 [])
  rw [show 28+10*k=7+5*(k+1)+9+(5*k+7) by omega]
  simpa only [List.append_nil] using h
theorem pureSmall1 : run0 table 20 (B 1 []) = some (B 8 []) := by rfl
theorem pureSmall2 : run0 table 18 (B 2 []) = some (B 7 []) := by rfl

theorem secondPrep (k j : Nat) (L : List Bool) :
    run0 table (11+5*k+5*j)
      (B (3*k+1) (u++rep tri j++L)) =
      some ⟨1,L,true::(rep qword (j+1)++rep packet k++endPacket)⟩ := by
  have a := gatherFrom k ([true,false,true,true]++rep tri j++L)
  have b := bsecond (rep tri j++L) (rep packet k++endPacket)
  have ab := join0 a b
  have c : run0 table (5*j)
      ⟨1,rep tri j++L,true::(qword++(rep packet k++endPacket))⟩ =
      some ⟨1,L,true::(rep qword j++qword++(rep packet k++endPacket))⟩ := by
    simpa only [List.nil_append,List.singleton_append,List.cons_append,List.append_assoc] using
      sweepL table 1 [] [true] tri qword 5 bgather j L (qword++(rep packet k++endPacket))
  have h := join0 ab c
  rw [show 11+5*k+5*j=(7+5*k)+4+5*j by omega]
  rw [←absorb]
  simpa only [←List.append_assoc (rep qword j) qword,
    rep_snoc qword j,rep,List.append_assoc,show [true,false,true,true]=ones 1++u by rfl] using h

theorem ePump (L R : List Bool) :
    run0 table 5 ⟨4,[false,false,false]++L,qword++R⟩ =
      some ⟨4,[false,false,false]++doutput++L,R⟩ := by rfl
theorem eExit (L R : List Bool) :
    run0 table 2 ⟨4,[false,false,false]++L,R⟩ =
      some ⟨1,false::true::false::L,R⟩ := by rfl
theorem eFinish (k j s : Nat) (L : List Bool) :
    run0 table (5*j+3*k+8)
      ⟨4,[false,false,false]++ones (s+2)++L,
        rep qword j++rep packet k++endPacket⟩ =
      some (B (3*k+5) (rep u (j+1)++ones s++L)) := by
  have a : run0 table (5*j)
      ⟨4,[false,false,false]++ones (s+2)++L,rep qword j++rep packet k++endPacket⟩ =
      some ⟨4,[false,false,false]++rep doutput j++ones (s+2)++L,
        rep packet k++endPacket⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepR table 4 [false,false,false] [] qword doutput 5 ePump j (ones (s+2)++L)
        (rep packet k++endPacket)
  have b := eExit (rep doutput j++ones (s+2)++L) (rep packet k++endPacket)
  have c := returnAll k (true::false::(rep doutput j++ones (s+2)++L))
  have h := join0 (join0 a b) c
  rw [show 5*j+3*k+8=5*j+2+(3*k+6) by omega]
  rw [show 3*k+5=3*k+4+1 by omega,←absorb]
  rw [←rotateOut j s L]
  exact h

theorem cap0 (R : List Bool) :
    run0 table 9 ⟨1,[],true::(qword++qword++R)⟩ =
      some ⟨4,[false,false,false]++ones 5,R⟩ := by rfl
theorem cap2 (R : List Bool) :
    run0 table 16 ⟨1,[true,true],true::(qword++R)⟩ =
      some ⟨4,[false,false,false]++ones 6,R⟩ := by rfl

theorem secondary0 (k j : Nat) :
    run0 table (33+8*k+10*j)
      (B (3*k+1) (u++ones (3*(j+1)))) =
      some (B (3*k+5) (rep u (j+1)++ones 3)) := by
  have a := secondPrep k (j+1) []
  have b := cap0 (rep qword j++rep packet k++endPacket)
  have ab := join0 a (show run0 table 9
      ⟨1,[],true::(rep qword ((j+1)+1)++rep packet k++endPacket)⟩ =
      some ⟨4,[false,false,false]++ones 5,rep qword j++rep packet k++endPacket⟩ from by
    simpa only [rep,List.append_assoc] using b)
  have h := join0 ab (eFinish k j 3 [])
  rw [show 33+8*k+10*j=11+5*k+5*(j+1)+9+(5*j+3*k+8) by omega]
  simpa only [ones_tri,List.append_nil] using h

theorem secondary2 (k j : Nat) :
    run0 table (35+8*k+10*j)
      (B (3*k+1) (u++ones (3*j+2))) =
      some (B (3*k+5) (rep u (j+1)++ones 4)) := by
  have a := secondPrep k j (ones 2)
  have b := cap2 (rep qword j++rep packet k++endPacket)
  have ab := join0 a (show run0 table 16
      ⟨1,ones 2,true::(rep qword (j+1)++rep packet k++endPacket)⟩ =
      some ⟨4,[false,false,false]++ones 6,rep qword j++rep packet k++endPacket⟩ from by
    simpa only [rep,List.append_assoc,show ones 2=[true,true] by rfl] using b)
  have h := join0 ab (eFinish k j 4 [])
  rw [show 35+8*k+10*j=11+5*k+5*j+16+(5*j+3*k+8) by omega]
  simpa only [ones_tri,←ones_add,List.append_nil,List.append_assoc] using h

theorem cap1 (R : List Bool) :
    run0 table 10 ⟨1,[true],true::(qword++R)⟩ =
      some ⟨0,false::ones 6,R⟩ := by rfl
theorem aPump (L R : List Bool) :
    run0 table 3 ⟨0,false::L,qword++R⟩ =
      some ⟨0,false::(tri++L),R⟩ := by rfl
theorem aGather (j s : Nat) (R : List Bool) :
    run0 table (3*j) ⟨0,false::ones s,rep qword j++R⟩ =
      some ⟨0,false::ones (3*j+s),R⟩ := by
  rw [ones_add]
  simpa only [List.nil_append,List.singleton_append,List.cons_append,ones_tri,List.append_assoc] using
    sweepR table 0 [false] [] qword tri 3 aPump j (ones s) R

theorem aCap (L R : List Bool) :
    run0 table 5 ⟨0,false::L,packet++R⟩ =
      some ⟨2,false::(tri++L),R⟩ := by rfl
theorem aFinish (k s : Nat) :
    run0 table (12+5*k)
      ⟨0,false::ones (s+1),rep packet (k+1)++endPacket⟩ =
      some (B 4 (rep u (k+1)++ones (s+2))) := by
  have a := aCap (ones (s+1)) (rep packet k++endPacket)
  have a' : run0 table 5
      ⟨0,false::ones (s+1),rep packet (k+1)++endPacket⟩ =
      some ⟨2,false::(ones ((s+2)+2)++[]),rep packet k++endPacket⟩ := by
    rw [show (s+2)+2=3+(s+1) by omega,ones_add 3 (s+1)]
    simpa only [rep,List.append_assoc,List.append_nil,show tri=ones 3 by rfl] using a
  have h := join0 a' (cFinish k (s+2) [])
  rw [show 12+5*k=5+(5*k+7) by omega]
  simpa only [List.append_nil] using h

theorem secondary1 (k j : Nat) :
    run0 table (38+10*k+8*j)
      (B (3*(k+1)+1) (u++ones (3*j+1))) =
      some (B 4 (rep u (k+1)++ones (3*j+7))) := by
  have a := secondPrep (k+1) j (ones 1)
  have b := cap1 (rep qword j++rep packet (k+1)++endPacket)
  have ab := join0 a (show run0 table 10
      ⟨1,ones 1,true::(rep qword (j+1)++rep packet (k+1)++endPacket)⟩ =
      some ⟨0,false::ones 6,rep qword j++rep packet (k+1)++endPacket⟩ from by
    simpa only [rep,List.append_assoc,show ones 1=[true] by rfl] using b)
  have c := aGather j 6 (rep packet (k+1)++endPacket)
  rw [←List.append_assoc] at c
  have abc := join0 ab c
  have h := join0 abc (aFinish k (3*j+5))
  rw [show 38+10*k+8*j=11+5*(k+1)+5*j+10+3*j+(12+5*k) by omega]
  simpa only [ones_tri,←ones_add,List.append_assoc] using h

theorem specialCap (R : List Bool) :
    run0 table 30
      ⟨4,[true,false,true,true]++ones 5++u++u++ones 4,R⟩ =
      some ⟨0,false::ones 18,R⟩ := by rfl
theorem specialReturn (k : Nat) :
    run0 table (54+10*k) (B (3*(k+1)+1) (u++ones 5++u++u++ones 4)) =
      some (B 4 (rep u (k+1)++ones 19)) := by
  have a := gatherFrom (k+1) ([true,false,true,true]++ones 5++u++u++ones 4)
  have b := specialCap (rep packet (k+1)++endPacket)
  have h := join0 (join0 a b) (aFinish k 17)
  rw [show 54+10*k=7+5*(k+1)+30+(12+5*k) by omega]
  rw [←absorb]
  simpa only [List.append_assoc,show [true,false,true,true]=ones 1++u by rfl] using h

theorem finalQuery (k : Nat) (L : List Bool) :
    run0 table (8+5*k) (B (3*k) (u++L)) =
      some ⟨0,true::true::L,false::(rep packet k++endPacket)⟩ := by
  have a := gatherFrom k (u++L)
  have b : run0 table 1 ⟨4,u++L,rep packet k++endPacket⟩ =
      some ⟨0,true::true::L,false::(rep packet k++endPacket)⟩ := by rfl
  rw [show 8+5*k=7+5*k+1 by omega]
  exact join0 a b
#print axioms pairMany
#print axioms specialReturn
#print axioms secondary0
#print axioms secondary1
#print axioms secondary2
#print axioms finalQuery
end BB6.Agent9Raw55OLF1LE434
