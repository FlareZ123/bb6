import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD37
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal discovery-46865799811/1RD.json row 37, only F1 absent.
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | _,_ => none

def p : List Bool := [false,true,true,true,true,true,true]
def P : List Bool := [true,true,false,true,false,true,false]
-- X and J exclude the scanned 0 and 1 respectively.
def X : List Bool := [false,false,true,false,true]
def J : List Bool := [false,false,true,false,true,false,true,false]
def a : List Bool := [true,false,true,false]
def U (k : Nat) : List Bool := true::rep [false,true] k
def short : List Bool := [true,true,false,true,false,true]
def A0 (L R : List Bool) : Z0 := ⟨0,[false]++L,X++R⟩
def A1 (L R : List Bool) : Z0 := ⟨0,[true]++L,J++R⟩
def C (n : Nat) (R : List Bool) : Z0 := ⟨0,[],X++rep P n++R⟩

theorem rightStep (L R : List Bool) :
    run0 table 27 (A0 L (P++R)) = some (A0 (p++L) R) := rfl
theorem leftStep (L R : List Bool) :
    run0 table 19 (A1 (p++L) R) = some (A1 L (P++R)) := rfl
theorem boundary (R : List Bool) :
    run0 table 26 (A1 [] R) = some (C 1 R) := rfl
theorem altEntry (L T : List Bool) :
    run0 table 51 (A0 (p++L) (a++T)) = some (A1 L (P++true::T)) := rfl
theorem shortEntry (L : List Bool) :
    run0 table 93 (A0 (p++L) short) = some (A1 L (P++P++[true])) := rfl
theorem endEntry (L : List Bool) :
    run0 table 223 (A0 (p++p++p++L) [true]) = some (A1 L (U 14)) := rfl

theorem rightSweep (n : Nat) (L R : List Bool) :
    run0 table (27*n) (A0 L (rep P n++R)) =
      some (A0 (rep p n++L) R) := by
  simpa only [A0,List.append_assoc] using
    sweepR table 0 [false] X P p 27 (by intro L R; rfl) n L R

-- A left move into the blank exterior uses the empty-list scanned-zero
-- representation. The first right step agrees with an explicit false.
theorem rightSweepStart (n : Nat) (R : List Bool) :
    run0 table (27*(n+1)) (C (n+1) R) =
      some (A0 (rep p (n+1)) R) := by
  have h := rightSweep (n+1) [] R
  rw [List.append_nil] at h
  rw [show 27*(n+1)=27*n+26+1 by omega] at h ⊢
  exact h

theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table (19*n) (A1 (rep p n++L) R) =
      some (A1 L (rep P n++R)) := by
  simpa only [A1,List.append_assoc] using
    sweepL table 0 [true] J p P 19 (by intro L R; rfl) n L R

theorem finish (n : Nat) (R : List Bool) :
    run0 table (19*n+26) (A1 (rep p n) R) = some (C (n+1) R) := by
  have h := leftSweep n [] R
  rw [List.append_nil] at h
  have g := boundary (rep P n++R)
  have f := join0 h g
  simpa only [C,rep,List.append_assoc,List.nil_append] using f

theorem rightCount (n : Nat) (R : List Bool) : C n (P++R) = C (n+1) R := by
  unfold C
  simp only [rep, List.append_assoc]
  rw [← List.append_assoc (rep P n) P R, rep_snoc]
  simp only [List.append_assoc]

theorem altReturn (n : Nat) (T : List Bool) :
    run0 table (46*(n+1)+58) (C (n+1) (a++T)) =
      some (C (n+2) (true::T)) := by
  have h1 := rightSweepStart n (a++T)
  simp only [rep,List.append_nil] at h1
  have h2 := altEntry (rep p n) T
  have h3 := finish n (P++true::T)
  have h := join0 (join0 h1 h2) h3
  rw [rightCount] at h
  rw [show 27*(n+1)+51+(19*n+26)=46*(n+1)+58 by omega] at h
  exact h

theorem shortReturn (n : Nat) :
    run0 table (46*(n+1)+100) (C (n+1) short) =
      some (C (n+3) (U 0)) := by
  have h1 := rightSweepStart n short
  simp only [rep,List.append_nil] at h1
  have h2 := shortEntry (rep p n)
  have h3 := finish n (P++P++[true])
  have h := join0 (join0 h1 h2) h3
  simp only [List.append_assoc] at h
  rw [rightCount,rightCount] at h
  rw [show 27*(n+1)+93+(19*n+26)=46*(n+1)+100 by omega] at h
  exact h

theorem endReturn (n : Nat) :
    run0 table (46*(n+3)+192) (C (n+3) (U 0)) =
      some (C (n+1) (U 14)) := by
  have h1 := rightSweepStart (n+2) [true]
  simp only [rep,List.append_nil,List.append_assoc] at h1
  have h2 := endEntry (rep p n)
  have h3 := finish n (U 14)
  have h := join0 (join0 h1 h2) h3
  rw [show 27*(n+3)+223+(19*n+26)=46*(n+3)+192 by omega] at h
  exact h

theorem phase14 (n : Nat) :
    run0 table (46*(n+1)+58) (C (n+1) (U 14)) =
      some (C (n+3) (U 9)) := by
  have h := altReturn n (U 12)
  change run0 table (46*(n+1)+58) (C (n+1) (U 14)) =
    some (C (n+2) (P++U 9)) at h
  rw [rightCount] at h
  exact h

theorem phase9 (n : Nat) :
    run0 table (46*(n+1)+58) (C (n+1) (U 9)) =
      some (C (n+3) (U 4)) := by
  have h := altReturn n (U 7)
  change run0 table (46*(n+1)+58) (C (n+1) (U 9)) =
    some (C (n+2) (P++U 4)) at h
  rw [rightCount] at h
  exact h

theorem phase4 (n : Nat) :
    run0 table (46*(n+1)+58) (C (n+1) (U 4)) =
      some (C (n+2) short) := altReturn n (U 2)

theorem cycle (n : Nat) :
    run0 table (230*(n+1)+1294) (C (n+1) (U 14)) =
      some (C (n+6) (U 14)) := by
  have h := join0 (join0 (join0 (join0 (phase14 n) (phase9 (n+2)))
    (phase4 (n+4))) (shortReturn (n+5))) (endReturn (n+5))
  rw [show 46*(n+1)+58+(46*(n+3)+58)+(46*(n+5)+58)+
    (46*(n+6)+100)+(46*(n+8)+192)=230*(n+1)+1294 by omega] at h
  exact h

def family (k : Nat) : Z0 := C (5*k+5) (U 14)
def cost (k : Nat) : Nat := 230*(5*k+5)+1294

theorem seed : run0 table 1586 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (k : Nat) :
    run0 table (cost k) (family k) = some (family (k+1)) := by
  have h := cycle (5*k+4)
  rw [show 5*k+4+1=5*k+5 by omega, show 5*k+4+6=5*(k+1)+5 by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1586 cost seed (by intro k; unfold cost; omega) growth m hm

#print axioms cycle
#print axioms never
end BB6.Agent32Raw30ZeroREOneRD37
