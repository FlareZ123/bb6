import SweepPumping
namespace BB6.Agent32Raw30OneREOneRDR58
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def T (n : Nat) : List Bool := false :: List.replicate n true
abbrev P : List Bool := T 3
abbrev Q : List Bool := T 11
def H : List Bool := [false,true]
def S : List Bool := [false,false,false,true]
def V : List Bool := [false,false,true]
def U : List Bool := [false,false,false,false,true]
def R (n : Nat) : List Bool := [true] ++ rep H n
def W : List Bool := S ++ rep H 4
def J : List Bool := rep H 4 ++ S
def C (l r : List Bool) : Z0 := ⟨0,l,r⟩

-- A complete local return is checked for arbitrary untouched tails.
theorem entry1 (L : List Bool) :
    run0 table 15 (C (T 1++P++L) ([])) = some (C (T 4++L) (R 1++V)) := by rfl

theorem p4 (L Rr : List Bool) :
    run0 table 8 (C (T 4++P++L) (R 1++Rr)) = some (C (T 4++L) (R 1++S++Rr)) := by rfl

theorem switch4 (L Rr : List Bool) :
    run0 table 8 (C (T 4++Q++L) (R 1++Rr)) = some (C (T 12++L) (R 1++S++Rr)) := by rfl

theorem q12first (L Rr : List Bool) :
    run0 table 16 (C (T 12++Q++L) (R 1++Rr)) = some (C (T 12++L) (R 5++S++Rr)) := by rfl

theorem q12 (L Rr : List Bool) :
    run0 table 16 (C (T 12++Q++L) (R 5++Rr)) = some (C (T 12++L) (R 5++W++Rr)) := by rfl

theorem b24 (Rr : List Bool) :
    run0 table 16 (C (T 12++T 24) (R 5++Rr)) = some (C (T 25) (R 5++W++Rr)) := by rfl

theorem b25 (Rr : List Bool) :
    run0 table 30 (C (T 25) (R 5++Rr)) = some (C (T 2) (R 11++W++Rr)) := by rfl

theorem right1 (Rr : List Bool) :
    run0 table 96 (C (T 2) (R 11++S++Rr)) = some (C (T 1++T 19++T 8) (V++Rr)) := by rfl

theorem qright (L Rr : List Bool) :
    run0 table 24 (C (T 1++L) (V++J++Rr)) = some (C (T 1++Q++L) (V++Rr)) := by rfl

theorem pright (L Rr : List Bool) :
    run0 table 4 (C (T 1++L) (V++S++Rr)) = some (C (T 1++P++L) (V++Rr)) := by rfl

theorem end1 (L : List Bool) :
    run0 table 4 (C (T 1++L) (V++V)) = some (C (T 1++P++L) (H)) := by rfl

theorem entry2 (L : List Bool) :
    run0 table 12 (C (T 1++P++L) (H)) = some (C (T 5++L) ([true]++V)) := by rfl

theorem p5first (L : List Bool) :
    run0 table 10 (C (T 5++P++L) ([true]++V)) = some (C (T 5++L) (R 1++U)) := by rfl

theorem p5 (L Rr : List Bool) :
    run0 table 10 (C (T 5++P++L) (R 1++Rr)) = some (C (T 5++L) (R 1++S++Rr)) := by rfl

theorem switch5 (L Rr : List Bool) :
    run0 table 10 (C (T 5++Q++L) (R 1++Rr)) = some (C (T 13++L) (R 1++S++Rr)) := by rfl

theorem q13first (L Rr : List Bool) :
    run0 table 18 (C (T 13++Q++L) (R 1++Rr)) = some (C (T 13++L) (R 5++S++Rr)) := by rfl

theorem q13 (L Rr : List Bool) :
    run0 table 18 (C (T 13++Q++L) (R 5++Rr)) = some (C (T 13++L) (R 5++W++Rr)) := by rfl

theorem b19 (L Rr : List Bool) :
    run0 table 18 (C (T 13++T 19++L) (R 5++Rr)) = some (C (T 21++L) (R 5++W++Rr)) := by rfl

theorem b8 (Rr : List Bool) :
    run0 table 26 (C (T 21++T 8) (R 5++Rr)) = some (C (T 10) (R 9++W++Rr)) := by rfl

theorem b10 (Rr : List Bool) :
    run0 table 14 (C (T 10) (R 9++Rr)) = some (C (T 1) (R 4++S++rep H 8++Rr)) := by rfl

theorem right2 (Rr : List Bool) :
    run0 table 128 (C (T 1) (R 4++S++rep H 8++S++Rr)) = some (C (T 1++T 15++T 16) (V++Rr)) := by rfl

theorem end2 (L : List Bool) :
    run0 table 4 (C (T 1++L) (V++U)) = some (C (T 1++P++L) (S)) := by rfl

theorem entry3 (L : List Bool) :
    run0 table 14 (C (T 1++P++L) (S)) = some (C (T 5++L) (R 1++[false])) := by rfl

theorem b15 (L Rr : List Bool) :
    run0 table 18 (C (T 13++T 15++L) (R 5++Rr)) = some (C (T 17++L) (R 5++W++Rr)) := by rfl

theorem b16 (Rr : List Bool) :
    run0 table 22 (C (T 17++T 16) (R 5++Rr)) = some (C (T 18) (R 7++W++Rr)) := by rfl

theorem b18 (Rr : List Bool) :
    run0 table 22 (C (T 18) (R 7++Rr)) = some (C (T 1) (R 8++S++rep H 6++Rr)) := by rfl

theorem right3 (Rr : List Bool) :
    run0 table 142 (C (T 1) (R 8++S++rep H 6++S++Rr)) = some (C (T 1++T 24) (V++J++Rr)) := by rfl

theorem end3 (L : List Bool) :
    run0 table 4 (C (T 1++L) (V++[false])) = some (C (T 1++P++L) ([])) := by rfl

-- Rotation of the right-hand packet encoding.
theorem turn (n : Nat) : rep W n ++ S = S ++ rep J n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    change (W ++ rep W n) ++ S = S ++ (J ++ rep J n)
    rw [List.append_assoc,ih]
    simp only [W,J,List.append_assoc]

theorem leftSweep (lp lq : List Bool) (kp kq : Nat)
    (hp : ∀ L Rr, run0 table kp (C (lp++P++L) (R 1++Rr)) =
      some (C (lp++L) (R 1++S++Rr)))
    (hs : ∀ L Rr, run0 table kp (C (lp++Q++L) (R 1++Rr)) =
      some (C (lq++L) (R 1++S++Rr)))
    (hf : ∀ L Rr, run0 table kq (C (lq++Q++L) (R 1++Rr)) =
      some (C (lq++L) (R 5++S++Rr)))
    (hq : ∀ L Rr, run0 table kq (C (lq++Q++L) (R 5++Rr)) =
      some (C (lq++L) (R 5++W++Rr)))
    (a b : Nat) (L Rr : List Bool) :
    run0 table (kp*(a+1)+kq*(b+1))
      (C (lp++rep P a++rep Q (b+2)++L) (R 1++Rr)) =
      some (C (lq++L) (R 5++rep W b++rep S (a+2)++Rr)) := by
  have h1 := sweepL table 0 lp (R 1) P S kp hp a (rep Q (b+2)++L) Rr
  have h2 := hs (rep Q (b+1)++L) (rep S a++Rr)
  have h3 := hf (rep Q b++L) (S++rep S a++Rr)
  have h4 := sweepL table 0 lq (R 5) Q W kq hq b L (rep S (a+2)++Rr)
  simp only [C,rep,List.append_assoc] at h1 h2 h3 h4
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [Nat.mul_succ,Nat.mul_succ]
  rw [show kp*a+kp+(kq*b+kq)=kp*a+kp+kq+kq*b by omega]
  simpa only [C,rep,List.append_assoc] using h

theorem rightSweep (p q : Nat) (L Rr : List Bool) :
    run0 table (24*q+4*p) (C (T 1++L) (V++rep J q++rep S p++Rr)) =
      some (C (T 1++rep P p++rep Q q++L) (V++Rr)) := by
  have h1 := sweepR table 0 (T 1) V J Q 24 qright q L (rep S p++Rr)
  have h2 := sweepR table 0 (T 1) V S P 4 pright p (rep Q q++L) Rr
  simp only [List.append_assoc] at h1 h2
  simpa only [C,List.append_assoc] using join0 h1 h2

theorem rotatePackets (a b : Nat) (Rr : List Bool) :
    rep W b ++ rep S (a+1) ++ Rr =
      S ++ rep J b ++ rep S a ++ Rr := by
  simp only [rep]
  rw [← List.append_assoc (rep W b) S (rep S a)]
  rw [turn]

def F0 (a b : Nat) : Z0 :=
  C (T 1++rep P (a+2)++rep Q (b+2)++T 24) []
def F1 (a b : Nat) : Z0 :=
  C (T 1++rep P (a+3)++rep Q (b+2)++T 19++T 8) H
def F2 (a b : Nat) : Z0 :=
  C (T 1++rep P (a+3)++rep Q (b+2)++T 15++T 16) S

theorem phase1 (a b : Nat) :
    run0 table (249+12*a+40*b) (F0 a b) = some (F1 a b) := by
  have h1 := entry1 (rep P (a+1)++rep Q (b+2)++T 24)
  have h2 := leftSweep (T 4) (T 12) 8 16 p4 switch4 q12first q12 (a+1) b (T 24) V
  have h3 := b24 (rep W b++rep S (a+3)++V)
  have h4 : run0 table 30 (C (T 25) (R 5++rep W (b+1)++rep S (a+3)++V)) =
      some (C (T 2) (R 11++(rep W (b+2)++rep S (a+3)++V))) := by
    simpa only [rep,List.append_assoc] using b25 (rep W (b+1)++rep S (a+3)++V)
  rw [rotatePackets (a+2) (b+2) V] at h4
  have h5 := right1 (rep J (b+2)++rep S (a+2)++V)
  have h6 := rightSweep (a+2) (b+2) (T 19++T 8) V
  have h7 := end1 (rep P (a+2)++rep Q (b+2)++T 19++T 8)
  simp only [rep,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7
  have h := join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7
  rw [show 249+12*a+40*b=15+(8*(a+1+1)+16*(b+1))+16+30+96+(24*(b+2)+4*(a+2))+4 by omega]
  simpa only [F0,F1,rep,List.append_assoc] using h

theorem phase2 (a b : Nat) :
    run0 table (306+14*a+42*b) (F1 a b) = some (F2 a b) := by
  have h1 := entry2 (rep P (a+2)++rep Q (b+2)++T 19++T 8)
  have h2 := p5first (rep P (a+1)++rep Q (b+2)++T 19++T 8)
  have h3 := leftSweep (T 5) (T 13) 10 18 p5 switch5 q13first q13 (a+1) b (T 19++T 8) U
  have h4 := b19 (T 8) (rep W b++rep S (a+3)++U)
  have h5 := b8 (rep W (b+1)++rep S (a+3)++U)
  have h6 := b10 (rep W (b+2)++rep S (a+3)++U)
  conv at h6 => rhs; rw [rotatePackets (a+2) (b+2) U]
  have h7 := right2 (rep J (b+2)++rep S (a+2)++U)
  have h8 := rightSweep (a+2) (b+2) (T 15++T 16) U
  have h9 := end2 (rep P (a+2)++rep Q (b+2)++T 15++T 16)
  simp only [rep,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9
  rw [show 306+14*a+42*b=12+10+(10*(a+1+1)+18*(b+1))+18+26+14+128+(24*(b+2)+4*(a+2))+4 by omega]
  simpa only [F1,F2,rep,List.append_assoc] using h

theorem phase3 (a b : Nat) :
    run0 table (354+14*a+42*b) (F2 a b) = some (F0 (a+2) (b+1)) := by
  have h1 := entry3 (rep P (a+2)++rep Q (b+2)++T 15++T 16)
  have h2 := leftSweep (T 5) (T 13) 10 18 p5 switch5 q13first q13 (a+2) b (T 15++T 16) [false]
  have h3 := b15 (T 16) (rep W b++rep S (a+4)++[false])
  have h4 := b16 (rep W (b+1)++rep S (a+4)++[false])
  have h5 := b18 (rep W (b+2)++rep S (a+4)++[false])
  conv at h5 => rhs; rw [rotatePackets (a+3) (b+2) [false]]
  have h6 := right3 (rep J (b+2)++rep S (a+3)++[false])
  have h7 := rightSweep (a+3) (b+3) (T 24) [false]
  have h8 := end3 (rep P (a+3)++rep Q (b+3)++T 24)
  simp only [rep,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7 h8
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8
  rw [show 354+14*a+42*b=14+(10*(a+2+1)+18*(b+1))+18+22+22+142+(24*(b+3)+4*(a+3))+4 by omega]
  simpa only [F2,F0,rep,List.append_assoc] using h

def family (n : Nat) : Z0 := F0 (2*n+3) n
def cost (n : Nat) : Nat := 1029+204*n

theorem seed : run0 table 1896 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := join0 (join0 (phase1 (2*n+3) n) (phase2 (2*n+3) n)) (phase3 (2*n+3) n)
  unfold cost family
  rw [show 1029+204*n=(249+12*(2*n+3)+40*n)+(306+14*(2*n+3)+42*n)+(354+14*(2*n+3)+42*n) by omega]
  rw [show 2*(n+1)+3=2*n+3+2 by omega]
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1896 cost seed (by intro n; unfold cost; omega) growth m hm

#print axioms phase1
#print axioms phase2
#print axioms phase3
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneRDR58
