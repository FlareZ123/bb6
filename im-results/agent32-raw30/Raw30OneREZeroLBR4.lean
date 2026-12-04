import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLBR4
open BB6Coverage BB6Coverage.Agent31Pump

def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def table : PartialMachine := tab
def P0 : List Bool := [false,false,true,true,true,true]
def P : List Bool := [false,false,true,true,true,true,true]
def Q0 : List Bool := [false,true,true,true,true,true]
def Q : List Bool := [false,true,true,true,true,true,true]
def B (R : List Bool) : Z0 := ⟨1,[],R⟩
def F (L R : List Bool) : Z0 := ⟨5,true::L,R⟩
def K (L R : List Bool) : Z0 := ⟨1,[true,true,true,true,true,true]++L,R⟩
def H (n : Nat) (R : List Bool) : Z0 := B (P0++rep P (n+1)++R)

theorem entry (R : List Bool) : run0 tab 8 (B (P0++R)) = some (F Q0 R) := rfl
theorem rstep (L R : List Bool) : run0 tab 7 (F L (P++R)) = some (F (Q++L) R) := rfl
theorem lstep (L R : List Bool) : run0 tab 17 (K (Q++L) R) = some (K L (P++R)) := rfl
theorem finish (R : List Bool) : run0 tab 31 (K Q0 R) = some (B (P0++P++R)) := rfl

theorem forward (n : Nat) (R : List Bool) :
    run0 tab (8+7*(n+1)) (H n R) = some (F (rep Q (n+1)++Q0) R) := by
  have h := sweepR tab 5 [true] [] P Q 7 rstep (n+1) Q0 R
  have h' : run0 tab (7*(n+1)) (F Q0 (rep P (n+1)++R)) = some (F (rep Q (n+1)++Q0) R) := by
    simpa only [F,List.nil_append,List.cons_append,List.append_assoc] using h
  have g := join0 (entry (rep P (n+1)++R)) h'
  simpa only [H,List.append_assoc] using g

theorem backward (n : Nat) (R : List Bool) :
    run0 tab (17*n+31) (K (rep Q n++Q0) R) = some (H n R) := by
  have h := sweepL tab 1 [true,true,true,true,true,true] [] Q P 17 lstep n Q0 R
  have h' : run0 tab (17*n) (K (rep Q n++Q0) R) = some (K Q0 (rep P n++R)) := by
    simpa only [K,List.nil_append,List.append_assoc] using h
  have g := join0 h' (finish (rep P n++R))
  simpa only [H,rep,List.append_assoc] using g

theorem hop0 (n t : Nat) (u v : List Bool)
    (bridge : ∀ L, run0 tab t (F L u) = some (K L v)) :
    run0 tab (24*n+t+63) (H n u) = some (H (n+1) v) := by
  have h := join0 (join0 (forward n u) (bridge (rep Q (n+1)++Q0))) (backward (n+1) v)
  simpa only [show 8+7*(n+1)+t+(17*(n+1)+31)=24*n+t+63 by omega] using h

theorem hop1 (n t : Nat) (u v : List Bool)
    (bridge : ∀ L, run0 tab t (F (Q++L) u) = some (K L v)) :
    run0 tab (24*n+t+46) (H n u) = some (H n v) := by
  have h := forward n u
  have h' : run0 tab (8+7*(n+1)) (H n u) = some (F (Q++(rep Q n++Q0)) u) := by
    simpa only [rep,List.append_assoc] using h
  have g := join0 (join0 h' (bridge (rep Q n++Q0))) (backward n v)
  simpa only [show 8+7*(n+1)+t+(17*n+31)=24*n+t+46 by omega] using g

theorem shift (n : Nat) (R : List Bool) : H n (P++R) = H (n+1) R := by
  have h : rep P (n+1) ++ P = rep P (n+1+1) := rep_snoc P (n+1)
  unfold H
  rw [← h]
  simp only [List.append_assoc]

def S0 : List Bool := [true,true,false]
def S1 : List Bool := [false,false,false,false,true,true,true,true,false]
def S2 : List Bool := [true,false,false,true,true,true,true,false]
def S3 : List Bool := [false,false,true,true,false,true,true,true,true,false]
def S4 : List Bool := [true,true,true,true,false]
def S5 : List Bool := [false,false,false,false,false,false,true,true,true,true,false]
def S6 : List Bool := [false,false,true,true,true,true,false,false,true,true,true,true,false]
def S7 : List Bool := [true,true,false,true,true,true,true,false]
def S8 : List Bool := [false,false,false,false,true,true,true,true,true,false]
def S9 : List Bool := [true,false,false,true,true,false]
def S10 : List Bool := [false,false,true,true,false,true,true,false]

theorem b0 (L : List Bool) : run0 tab 26 (F (Q++L) S0) = some (K L (S1)) := rfl

theorem b1 (L : List Bool) : run0 tab 35 (F L S1) = some (K L (S2)) := rfl

theorem b2 (L : List Bool) : run0 tab 14 (F (Q++L) S2) = some (K L (S3)) := rfl

theorem b3 (L : List Bool) : run0 tab 20 (F (Q++L) S3) = some (K L (P++S4)) := rfl

theorem b4 (L : List Bool) : run0 tab 30 (F (Q++L) S4) = some (K L (S5)) := rfl

theorem b5 (L : List Bool) : run0 tab 22 (F (Q++L) S5) = some (K L (S6)) := rfl

theorem b6 (L : List Bool) : run0 tab 17 (F L S6) = some (K L (S7)) := rfl

theorem b7 (L : List Bool) : run0 tab 14 (F (Q++L) S7) = some (K L (S8)) := rfl

theorem b8 (L : List Bool) : run0 tab 27 (F L S8) = some (K L (S9)) := rfl

theorem b9 (L : List Bool) : run0 tab 14 (F (Q++L) S9) = some (K L (S10)) := rfl

theorem b10 (L : List Bool) : run0 tab 20 (F (Q++L) S10) = some (K L (P++S0)) := rfl

theorem epoch (n : Nat) : run0 tab (264*n+1324) (H n S0) = some (H (n+5) S0) := by
  have h0 := hop1 n 26 S0 (S1) b0
  have h1 := hop0 n 35 S1 (S2) b1
  have h2 := hop1 (n+1) 14 S2 (S3) b2
  have h3 := hop1 (n+1) 20 S3 (P++S4) b3
  rw [shift] at h3
  have h4 := hop1 (n+2) 30 S4 (S5) b4
  have h5 := hop1 (n+2) 22 S5 (S6) b5
  have h6 := hop0 (n+2) 17 S6 (S7) b6
  have h7 := hop1 (n+3) 14 S7 (S8) b7
  have h8 := hop0 (n+3) 27 S8 (S9) b8
  have h9 := hop1 (n+4) 14 S9 (S10) b9
  have h10 := hop1 (n+4) 20 S10 (P++S0) b10
  rw [shift] at h10
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  simpa only [show (24*n+26+46)+(24*n+35+63)+(24*(n+1)+14+46)+(24*(n+1)+20+46)+(24*(n+2)+30+46)+(24*(n+2)+22+46)+(24*(n+2)+17+63)+(24*(n+3)+14+46)+(24*(n+3)+27+63)+(24*(n+4)+14+46)+(24*(n+4)+20+46)=264*n+1324 by omega] using h

def family (k : Nat) : Z0 := H (4+5*k) S0
def cost (k : Nat) : Nat := 1320*k+2380
theorem seed : run0 tab 1110 ⟨0,[],[]⟩ = some (family 0) := rfl
theorem growth (k : Nat) : run0 tab (cost k) (family k) = some (family (k+1)) := by
  have h := epoch (4+5*k)
  simpa only [family,cost,show 264*(4+5*k)+1324=1320*k+2380 by omega,show 4+5*k+5=4+5*(k+1) by omega] using h

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m :=
  never_of_growth tab family 1110 cost seed (by intro k; unfold cost; omega) growth m hm

#print axioms growth
#print axioms seed
#print axioms never
end BB6.Agent32Raw30OneREZeroLBR4
