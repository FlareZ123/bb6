import SweepPumping
namespace BB6.Agent32Raw30OneREOneLDR58
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => none
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def P : List Bool := [false,false,false,true,true,true,true,true,true,true]
def Q : List Bool := [true,true,true,false,true,true,false,true,true,true]
def U : List Bool := [true,true,true,true,true,true,true,true,true,true,true]
def W : List Bool := [false,false,true,true,true,false,true,true,false,true,true,true]
def s0 : List Bool := [false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true]
def s1 : List Bool := [false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true]
def s2 : List Bool := [false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,true,true,true,true,true,true,true]
def s3 : List Bool := [false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]
def za : List Bool := [false,false,true,true,true,false,false,false,true,true,true]
def zh : List Bool := [false,false,false,false,false,false,true,true,true,false,true,true,true]
def extra : List Bool := [false,true,true,true]

-- These are literal reductions for universally quantified, untouched tails.
theorem entry (R : List Bool) :
    run0 table 45 ⟨1,[],P++P++R⟩ = some ⟨3,W,U++R⟩ := by rfl

theorem forwardOne (L R : List Bool) :
    run0 table 30 ⟨3,W++L,U++P++R⟩ =
      some ⟨3,W++Q++L,U++R⟩ := by rfl

theorem backwardOne (L R : List Bool) :
    run0 table 28 ⟨1,Q++L,P++R⟩ =
      some ⟨1,L,P++P++R⟩ := by rfl

theorem middle1 (L R : List Bool) :
    run0 table 94 ⟨3,W++L,U++s0++R⟩ =
      some ⟨1,Q++L,P++s1++R⟩ := by rfl

theorem middle2 (L R : List Bool) :
    run0 table 124 ⟨3,W++L,U++s1++R⟩ =
      some ⟨1,Q++L,P++s2++R⟩ := by rfl

theorem middle3 (L R : List Bool) :
    run0 table 156 ⟨3,W++L,U++s2++R⟩ =
      some ⟨1,Q++L,P++s3++R⟩ := by rfl

theorem middleA (L R : List Bool) :
    run0 table 324 ⟨3,W++L,U++(s3++za)++R⟩ =
      some ⟨1,Q++L,P++(P++s0++zh)++R⟩ := by rfl

theorem middleH (L R : List Bool) :
    run0 table 302 ⟨3,W++L,U++(s3++zh)++R⟩ =
      some ⟨1,Q++L,P++(P++s0++za++extra)++R⟩ := by rfl

theorem backward (n : Nat) (L R : List Bool) :
    run0 table (28*n) ⟨1,rep Q n++L,P++R⟩ =
      some ⟨1,L,rep P n++P++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := backwardOne (rep Q n++L) R
    have h2 := ih (P++R)
    have h := join0 h1 h2
    rw [show 28*(n+1)=28+28*n by omega]
    rw [rep_snoc P n] at h
    simpa only [rep,List.append_assoc] using h

/-- n+2 blocks in the input; the parameter n is never bounded. -/
theorem phase (s t : List Bool) (m : Nat)
    (mid : ∀ L R, run0 table m ⟨3,W++L,U++s++R⟩ =
      some ⟨1,Q++L,P++t++R⟩)
    (n : Nat) (Y : List Bool) :
    run0 table (58*n+73+m) ⟨1,[],rep P (n+2)++s++Y⟩ =
      some ⟨1,[],rep P (n+2)++t++Y⟩ := by
  have h1 := entry (rep P n++s++Y)
  have h2 := sweepR table 3 W U P Q 30 forwardOne n [] (s++Y)
  simp only [List.append_nil,List.append_assoc] at h2
  have h1' : run0 table 45 ⟨1,[],rep P (n+2)++s++Y⟩ =
      some ⟨3,W,U++(rep P n++s++Y)⟩ := by
    simpa only [rep,List.append_assoc] using h1
  have h2' : run0 table (30*n) ⟨3,W,U++(rep P n++s++Y)⟩ =
      some ⟨3,W++rep Q n,U++s++Y⟩ := by
    simpa only [List.append_assoc] using h2
  have h3 := mid (rep Q n) Y
  have h4 := backward (n+1) [] (t++Y)
  simp only [List.append_nil] at h4
  have h3' : run0 table m ⟨3,W++rep Q n,U++s++Y⟩ =
      some ⟨1,rep Q (n+1),P++(t++Y)⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h := join0 (join0 (join0 h1' h2') h3') h4
  rw [show 58*n+73+m=45+30*n+m+28*(n+1) by omega]
  have hr : rep P (n+1)++P++(t++Y)=rep P (n+2)++t++Y := by
    rw [rep_snoc]
    simp only [rep,List.append_assoc]
  rw [hr] at h
  exact h

def A (n : Nat) (Y : List Bool) : Z0 :=
  ⟨1,[],rep P (n+2)++s0++za++Y⟩

def H (n : Nat) (Y : List Bool) : Z0 :=
  ⟨1,[],rep P (n+2)++s0++zh++Y⟩

theorem advanceA (n : Nat) (Y : List Bool) :
    run0 table (232*n+990) (A n Y) = some (H (n+1) Y) := by
  have h1 := phase s0 s1 94 middle1 n (za++Y)
  have h2 := phase s1 s2 124 middle2 n (za++Y)
  have h3 := phase s2 s3 156 middle3 n (za++Y)
  have h4 := phase (s3++za) (P++s0++zh) 324 middleA n Y
  simp only [List.append_assoc] at h1 h2 h3 h4
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 232*n+990=(58*n+73+94)+(58*n+73+124)+(58*n+73+156)+(58*n+73+324) by omega]
  unfold A H
  have he : rep P (n+1+2) = rep P (n+2)++P := by
    rw [rep_snoc]
    rfl
  rw [he]
  simpa only [List.append_assoc] using h

theorem advanceH (n : Nat) (Y : List Bool) :
    run0 table (232*n+968) (H n Y) = some (A (n+1) (extra++Y)) := by
  have h1 := phase s0 s1 94 middle1 n (zh++Y)
  have h2 := phase s1 s2 124 middle2 n (zh++Y)
  have h3 := phase s2 s3 156 middle3 n (zh++Y)
  have h4 := phase (s3++zh) (P++s0++za++extra) 302 middleH n Y
  simp only [List.append_assoc] at h1 h2 h3 h4
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 232*n+968=(58*n+73+94)+(58*n+73+124)+(58*n+73+156)+(58*n+73+302) by omega]
  unfold A H
  have he : rep P (n+1+2) = rep P (n+2)++P := by
    rw [rep_snoc]
    rfl
  rw [he]
  simpa only [List.append_assoc] using h

def Y0 : List Bool := [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true]

theorem seed : run0 table 6739 ⟨0,[],[]⟩ = some (A 3 Y0) := by rfl

def family (n : Nat) : Z0 := A (3+2*n) (rep extra n++Y0)

def cost (n : Nat) : Nat := 464*(3+2*n)+2190

theorem growth (n : Nat) : run0 table (cost n) (family n) =
    some (family (n+1)) := by
  unfold cost family
  have h := join0 (advanceA (3+2*n) (rep extra n++Y0))
    (advanceH (3+2*n+1) (rep extra n++Y0))
  rw [show 464*(3+2*n)+2190=(232*(3+2*n)+990)+(232*(3+2*n+1)+968) by omega]
  rw [show 3+2*(n+1)=3+2*n+1+1 by omega]
  simpa only [rep,List.append_assoc] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 6739 cost seed (by intro n; unfold cost; omega) growth m hm

#print axioms advanceA
#print axioms advanceH
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneLDR58
