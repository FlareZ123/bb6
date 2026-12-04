import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLBR3
open BB6Coverage BB6Coverage.Agent31Pump

def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨true,true,3⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def table : PartialMachine := tab
def P : List Bool := [false,false,true,true,true,true]
def Q : List Bool := [false,true,true,true,true,true]
def B (R : List Bool) : Z0 := ⟨1,[],R⟩
def D (L R : List Bool) : Z0 := ⟨3,true::L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,[true,true,true,true]++L,false::R⟩
def H (n : Nat) (R : List Bool) : Z0 := B (P ++ rep P n ++ R)

theorem entry (R : List Bool) : run0 tab 10 (B (P++R)) = some (D Q R) := rfl
theorem rstep (L R : List Bool) : run0 tab 18 (D L (P++R)) = some (D (Q++L) R) := rfl
theorem lstep (L R : List Bool) : run0 tab 14 (E (Q++L) R) = some (E L (P++R)) := rfl
theorem finish (R : List Bool) : run0 tab 13 (E [] R) = some (B (P++R)) := rfl

theorem forward (n : Nat) (R : List Bool) :
    run0 tab (10+18*n) (H n R) = some (D (Q++rep Q n) R) := by
  have h := sweepR tab 3 [true] [] P Q 18 rstep n Q R
  have h' : run0 tab (18*n) (D Q (rep P n++R)) = some (D (Q++rep Q n) R) := by
    simpa only [D,List.nil_append,List.cons_append,List.append_assoc,rep_snoc Q n] using h
  exact join0 (entry (rep P n++R)) h'

theorem backward (n : Nat) (R : List Bool) :
    run0 tab (14*n+13) (E (rep Q n) R) = some (H n R) := by
  have h := sweepL tab 4 [true,true,true,true] [false] Q P 14 lstep n [] R
  have h' : run0 tab (14*n) (E (rep Q n) R) = some (E [] (rep P n++R)) := by
    simpa only [E,List.nil_append,List.append_nil,List.cons_append,List.append_assoc] using h
  exact join0 h' (finish (rep P n++R))

theorem hop (n t : Nat) (u v : List Bool)
    (bridge : ∀ L, run0 tab t (D (Q++L) u) = some (E L v)) :
    run0 tab (32*n+t+23) (H n u) = some (H n v) := by
  have h := join0 (join0 (forward n u) (bridge (rep Q n))) (backward n v)
  simpa only [show 10+18*n+t+(14*n+13)=32*n+t+23 by omega] using h

theorem shift (n : Nat) (R : List Bool) : H n (P++R) = H (n+1) R := by
  have h : rep P n ++ P = rep P (n+1) := rep_snoc P n
  unfold H
  rw [← h]
  simp only [List.append_assoc]

def S0 : List Bool := [false,false,false,false,true,true,true,true,true,true,false]
def S1 : List Bool := [false,false,false,false,false,true,true,false]
def S2 : List Bool := [false,false,false,false,false,false,false,false,true,true,false]
def S3 : List Bool := [true,true,false,false,true,true,false]
def S4 : List Bool := [false,false,false,false,true,true,true,true,true,true,true,true,true,true,false]
def S5 : List Bool := [false,false,false,false,false,false,false,false,false,true,true,false]
def S6 : List Bool := [true,true,false,false,false,true,true,false]
def S7 : List Bool := [false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true,false]
def S8 : List Bool := [false,false,false,true,true,false,true,true,true,true,true,true,false]
def S9 : List Bool := [false,false,false,false,false,false,false,false,true,true,true,true,true,true,false]
def S10 : List Bool := [true,true,false,false,true,true,true,true,true,true,false]
def S11 : List Bool := [false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false]
def S12 : List Bool := [false,false,false,true,true,false,false,false,true,true,true,true,true,true,false]

theorem b0 (L : List Bool) : run0 tab 57 (D (Q++L) S0) = some (E L (P++S1)) := rfl

theorem b1 (L : List Bool) : run0 tab 137 (D (Q++L) S1) = some (E L (P++S2)) := rfl

theorem b2 (L : List Bool) : run0 tab 55 (D (Q++L) S2) = some (E L (P++S3)) := rfl

theorem b3 (L : List Bool) : run0 tab 87 (D (Q++L) S3) = some (E L (S4)) := rfl

theorem b4 (L : List Bool) : run0 tab 69 (D (Q++L) S4) = some (E L (P++S5)) := rfl

theorem b5 (L : List Bool) : run0 tab 55 (D (Q++L) S5) = some (E L (P++S6)) := rfl

theorem b6 (L : List Bool) : run0 tab 103 (D (Q++L) S6) = some (E L (S7)) := rfl

theorem b7 (L : List Bool) : run0 tab 51 (D (Q++L) S7) = some (E L (P++S8)) := rfl

theorem b8 (L : List Bool) : run0 tab 115 (D (Q++L) S8) = some (E L (P++S9)) := rfl

theorem b9 (L : List Bool) : run0 tab 55 (D (Q++L) S9) = some (E L (P++S10)) := rfl

theorem b10 (L : List Bool) : run0 tab 99 (D (Q++L) S10) = some (E L (S11)) := rfl

theorem b11 (L : List Bool) : run0 tab 51 (D (Q++L) S11) = some (E L (P++S12)) := rfl

theorem b12 (L : List Bool) : run0 tab 135 (D (Q++L) S12) = some (E L (P++P++S0)) := rfl

theorem epoch (n : Nat) : run0 tab (416*n+3320) (H n S0) = some (H (n+11) S0) := by
  have h0 := hop n 57 S0 (P++S1) b0
  rw [shift] at h0
  have h1 := hop (n+1) 137 S1 (P++S2) b1
  rw [shift] at h1
  have h2 := hop (n+2) 55 S2 (P++S3) b2
  rw [shift] at h2
  have h3 := hop (n+3) 87 S3 (S4) b3
  have h4 := hop (n+3) 69 S4 (P++S5) b4
  rw [shift] at h4
  have h5 := hop (n+4) 55 S5 (P++S6) b5
  rw [shift] at h5
  have h6 := hop (n+5) 103 S6 (S7) b6
  have h7 := hop (n+5) 51 S7 (P++S8) b7
  rw [shift] at h7
  have h8 := hop (n+6) 115 S8 (P++S9) b8
  rw [shift] at h8
  have h9 := hop (n+7) 55 S9 (P++S10) b9
  rw [shift] at h9
  have h10 := hop (n+8) 99 S10 (S11) b10
  have h11 := hop (n+8) 51 S11 (P++S12) b11
  rw [shift] at h11
  have h12 := hop (n+9) 135 S12 (P++P++S0) b12
  rw [List.append_assoc] at h12
  rw [shift] at h12
  rw [shift] at h12
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12
  simpa only [show (32*n+57+23)+(32*(n+1)+137+23)+(32*(n+2)+55+23)+(32*(n+3)+87+23)+(32*(n+3)+69+23)+(32*(n+4)+55+23)+(32*(n+5)+103+23)+(32*(n+5)+51+23)+(32*(n+6)+115+23)+(32*(n+7)+55+23)+(32*(n+8)+99+23)+(32*(n+8)+51+23)+(32*(n+9)+135+23)=416*n+3320 by omega] using h

def family (k : Nat) : Z0 := H (11*k) S0
def cost (k : Nat) : Nat := 4576*k+3320
theorem seed : run0 tab 136 ⟨0,[],[]⟩ = some (family 0) := rfl
theorem growth (k : Nat) : run0 tab (cost k) (family k) = some (family (k+1)) := by
  have h := epoch (11*k)
  simpa only [family,cost,show 416*(11*k)+3320=4576*k+3320 by omega,show 11*k+11=11*(k+1) by omega] using h

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m :=
  never_of_growth tab family 136 cost seed (by intro k; unfold cost; omega) growth m hm

#print axioms growth
#print axioms seed
#print axioms never
end BB6.Agent32Raw30OneREZeroLBR3
