import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V06FourPhase
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,23,11,6,13,13,2,19,3,5,17,0]
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some none
  | _,_ => none
def P : List Bool := [true,true,true,false]
def Q : List Bool := [true,true,true,true,false]
def W : List Bool := [true,true,false,true,true,true,true,false]
def pL : List Bool := [false,false,false,true]
def qL : List Bool := [false,false,false,false,true]
def wL : List Bool := [false,false,true,false,false,false,false,true]
def cap1 : List Bool := [true,false,false]
def cap2 : List Bool := [true,true,false,true,false]
def cap3 : List Bool := [true,false,true,true,true,false]
def capL : List Bool := [true,true,false]
def baseL : List Bool := [false,false,true,false,true]
def PP := P ++ P
def pLL := pL ++ pL
def tailWord (k b : Nat) := P ++ rep PP k ++ rep Q b ++ [true]
def front (k b : Nat) : Z0 := ⟨0,[false,false],cap1++tailWord k b⟩

theorem entry : run0 table 34 ⟨0,[],[]⟩ = some (front 0 0) := by rfl

theorem first (R : List Bool) :
    run0 table 6 ⟨0,[false,false],cap1++R⟩ = some ⟨0,[],cap2++R⟩ := by rfl

theorem start2 (R : List Bool) :
    run0 table 12 ⟨0,[],cap2++P++R⟩ = some ⟨0,baseL,[true]++P++R⟩ := by rfl

theorem rightP (L R : List Bool) :
    run0 table 8 ⟨0,[false]++L,[true]++P++R⟩ = some ⟨0,[false]++pL++L,[true]++R⟩ := by rfl

theorem rightPP (L R : List Bool) :
    run0 table 16 ⟨0,[false]++L,[true]++PP++R⟩ = some ⟨0,[false]++pLL++L,[true]++R⟩ := by rfl

theorem rightQ (L R : List Bool) :
    run0 table 9 ⟨0,[false]++L,[true]++Q++R⟩ = some ⟨0,[false]++qL++L,[true]++R⟩ := by rfl

theorem turn (L : List Bool) :
    run0 table 12 ⟨0,[false]++L,[true,true]⟩ = some ⟨0,[true]++L,[true,true,false,true]⟩ := by rfl

theorem leftQ (L R : List Bool) :
    run0 table 9 ⟨0,[true]++qL++L,capL++R⟩ = some ⟨0,[true]++L,capL++Q++R⟩ := by rfl

theorem leftPP (L R : List Bool) :
    run0 table 18 ⟨0,[true]++pLL++L,capL++R⟩ = some ⟨0,[true]++L,capL++W++R⟩ := by rfl

theorem finish2 (R : List Bool) :
    run0 table 21 ⟨0,[true]++pL++[false,true,false,true],capL++R⟩ = some ⟨0,[],cap3++W++R⟩ := by rfl

theorem third (R : List Bool) :
    run0 table 6 ⟨0,[],cap3++R⟩ = some ⟨0,[],W++R⟩ := by rfl

theorem start4 (R : List Bool) :
    run0 table 6 ⟨0,[],W++R⟩ = some ⟨0,[false,false,true],[true]++Q++R⟩ := by rfl

theorem rightW (L R : List Bool) :
    run0 table 16 ⟨0,[false]++L,([true]++Q)++W++R⟩ = some ⟨0,[false]++wL++L,([true]++Q)++R⟩ := by rfl

theorem leftW (L R : List Bool) :
    run0 table 12 ⟨0,[true]++wL++L,capL++R⟩ = some ⟨0,[true]++L,capL++PP++R⟩ := by rfl

theorem finish4 (R : List Bool) :
    run0 table 6 ⟨0,[true,false,true],capL++R⟩ = some ⟨0,[false,false],cap1++P++R⟩ := by rfl

theorem phase2 (k b : Nat) :
    run0 table (53+34*k+18*b) ⟨0,[],cap2++tailWord k b⟩ =
      some ⟨0,[],cap3++rep W (k+1)++rep Q b++[true]⟩ := by
  let R := rep Q b ++ [true]
  let L := pL ++ [false,true,false,true]
  have H1 := start2 (rep PP k ++ R)
  have H2 := rightP [false,true,false,true] (rep PP k ++ R)
  have H3 := sweepR table 0 [false] [true] PP pLL 16 rightPP k L R
  have H4 := sweepR table 0 [false] [true] Q qL 9 rightQ b (rep pLL k ++ L) [true]
  have H5 := turn (rep qL b ++ rep pLL k ++ L)
  have H6 := sweepL table 0 [true] capL qL Q 9 leftQ b (rep pLL k ++ L) [true]
  have H7 := sweepL table 0 [true] capL pLL W 18 leftPP k L R
  have H8 := finish2 (rep W k ++ R)
  simp only [L,R,List.append_assoc,List.cons_append,List.nil_append] at H1 H2 H3 H4 H5 H6 H7 H8
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 H1 H2) H3) H4) H5) H6) H7) H8
  rw [show 12+8+16*k+9*b+12+9*b+18*k+21=53+34*k+18*b by omega] at H
  simpa only [tailWord,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem phase4 (k b : Nat) :
    run0 table (70+28*k+18*b) ⟨0,[],rep W (k+2)++rep Q b++[true]⟩ =
      some (front (k+1) (b+1)) := by
  let R := rep Q b ++ [true]
  have H1 := start4 (rep W (k+1) ++ R)
  have H2 := sweepR table 0 [false] ([true]++Q) W wL 16 rightW (k+1) [false,true] R
  have H3 := sweepR table 0 [false] [true] Q qL 9 rightQ (b+1)
      (rep wL (k+1) ++ [false,true]) [true]
  have H4 := turn (rep qL (b+1) ++ rep wL (k+1) ++ [false,true])
  have H5 := sweepL table 0 [true] capL qL Q 9 leftQ (b+1)
      (rep wL (k+1) ++ [false,true]) [true]
  have H6 := sweepL table 0 [true] capL wL PP 12 leftW (k+1) [false,true]
      (rep Q (b+1) ++ [true])
  have H7 := finish4 (rep PP (k+1) ++ rep Q (b+1) ++ [true])
  simp only [R,rep,List.append_assoc,List.cons_append,List.nil_append] at H1 H2 H3 H4 H5 H6 H7
  have H := join0 (join0 (join0 (join0 (join0 (join0 H1 H2) H3) H4) H5) H6) H7
  rw [show 6+16*(k+1)+9*(b+1)+12+9*(b+1)+12*(k+1)+6=70+28*k+18*b by omega] at H
  simpa only [front,tailWord,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem next (k b : Nat) :
    run0 table (135+62*k+36*b) (front k b) = some (front (k+1) (b+1)) := by
  have H1 := first (tailWord k b)
  have H2 := phase2 k b
  have H3 := third (rep W (k+1) ++ rep Q b ++ [true])
  have H4 := phase4 k b
  simp only [front,rep,List.append_assoc] at H1 H2 H3 H4
  have H := join0 (join0 (join0 H1 H2) H3) H4
  rw [show 6+(53+34*k+18*b)+6+(70+28*k+18*b)=135+62*k+36*b by omega] at H
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_return table (fun z => ∃ k b, z = front k b) 34 _ _ m hm
  · exact ⟨front 0 0,⟨0,0,rfl⟩,entry⟩
  · intro z hz
    obtain ⟨k,b,rfl⟩ := hz
    exact ⟨135+62*k+36*b,front (k+1) (b+1),by omega,⟨k+1,b+1,rfl⟩,next k b⟩
#print axioms next
#print axioms never
end BB6.Agent49.Box27D02V06FourPhase
