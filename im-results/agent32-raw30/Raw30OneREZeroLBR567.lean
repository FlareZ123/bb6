import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREZeroLBR567
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | left | right | cycle
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,2⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some (match v with
      | .left => ⟨false,false,1⟩
      | .right => ⟨false,true,1⟩
      | .cycle => ⟨false,false,2⟩))
  | _,_ => none

def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def P : List Bool := [true,false]
def Z : List Bool := [false,false]
def H : List Bool := [true,true,false]
def S (n m : Nat) : List Bool := false::(rep P n ++ H ++ rep P m)
def T (m : Nat) : List Bool := false::rep P (m+1)

def base : Variant → Nat
  | .left => 0
  | .right => 0
  | .cycle => 1

def lc : Variant → Nat
  | .left => 8
  | .right => 10
  | .cycle => 10

def ec : Variant → Nat
  | .left => 1
  | .right => 3
  | .cycle => 11

def pc (n : Nat) : Nat := 2*n+7

theorem enter (v : Variant) (L R : List Bool) (h : L.headD false = false) :
    run0 (table v) 1 (B L (false::R)) = some (C (false::true::L.tail) R) := by
  cases L with
  | nil => cases v <;> rfl
  | cons b L =>
    cases b
    · cases v <;> rfl
    · simp at h

theorem scan1 (v : Variant) (L R : List Bool) :
    run0 (table v) 2 (C (false::L) (P++R)) =
      some (C (false::(Z++L)) R) := by
  cases v <;> rfl

theorem scan (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) (C (false::L) (rep P n++R)) =
      some (C (false::(rep Z n++L)) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scan1 v L (rep P n++R)) (ih (Z++L))
    have he : rep Z n ++ (Z++L) = rep Z (n+1)++L := by
      rw [← List.append_assoc, rep_snoc]
      rfl
    rw [he] at h
    simpa only [rep,List.append_assoc,show 2+2*n=2*(n+1) by omega] using h

theorem prepBridge (v : Variant) (L R : List Bool) :
    run0 (table v) 6 (C (false::L) (H++R)) =
      some (B (false::L) (false::(P++R))) := by
  cases v <;> rfl

theorem prepare (v : Variant) (n m : Nat) (L : List Bool)
    (hL : L.headD false = false) :
    run0 (table v) (pc n) (B L (S n m)) =
      some (B (false::(rep Z n++true::L.tail)) (T m)) := by
  have h1 := enter v L (rep P n++H++rep P m) hL
  have h2 := scan v n (true::L.tail) (H++rep P m)
  have h3 := prepBridge v (rep Z n++true::L.tail) (rep P m)
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  simpa only [S,T,rep,pc,List.append_assoc,show 1+2*n+6=2*n+7 by omega] using h

theorem turn (v : Variant) (L : List Bool) :
    run0 (table v) 7 (C (false::(Z++L)) []) =
      some (F (Z++L) H) := by
  cases v <;> rfl

theorem fstep (v : Variant) (L R : List Bool) :
    run0 (table v) (lc v) (F (Z++L) (H++R)) =
      some (F L (H++P++R)) := by
  cases v <;> rfl

theorem fsweep (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (lc v*n) (F (rep Z n++L) (H++R)) =
      some (F L (H++rep P n++R)) := by
  induction n generalizing R with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 := fstep v (rep Z n++L) R
    have h2 := ih (P++R)
    have h := join0 h1 (by simpa only [List.append_assoc] using h2)
    have he : rep P n ++ (P++R) = rep P (n+1)++R := by
      rw [← List.append_assoc, rep_snoc]
      rfl
    rw [he] at h
    rw [Nat.mul_succ,Nat.add_comm (lc v*n) (lc v)]
    simpa only [rep,List.append_assoc] using h

theorem tailBridge (v : Variant) (L : List Bool) (m : Nat) :
    run0 (table v) (ec v) (F (true::(rep Z (base v)++L)) (H++rep P m)) =
      some (B L (S (base v) m)) := by
  cases v <;> rfl

def bc (v : Variant) (m : Nat) : Nat := 8+(2+lc v)*(m+1)+ec v

theorem auxBase (v : Variant) (m : Nat) (L : List Bool) :
    run0 (table v) (bc v m) (B (false::(rep Z (base v)++L)) (T m)) =
      some (B L (S (base v) (m+1))) := by
  have h1 := enter v (false::(rep Z (base v)++L)) (rep P (m+1)) rfl
  have h2 := scan v (m+1) (true::(rep Z (base v)++L)) []
  have h2' : run0 (table v) (2*(m+1))
      (C (false::true::(rep Z (base v)++L)) (rep P (m+1))) =
      some (C (false::(Z++(rep Z m++true::(rep Z (base v)++L)))) []) := by
    simpa only [rep,List.append_nil,List.append_assoc] using h2
  have h3 := turn v (rep Z m++true::(rep Z (base v)++L))
  have h4 := fsweep v (m+1) (true::(rep Z (base v)++L)) []
  have h4' : run0 (table v) (lc v*(m+1))
      (F (Z++(rep Z m++true::(rep Z (base v)++L))) H) =
      some (F (true::(rep Z (base v)++L)) (H++rep P (m+1))) := by
    simpa only [rep,List.append_nil,List.append_assoc] using h4
  have h5 := tailBridge v L (m+1)
  have h := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5
  have he : 1+2*(m+1)+7+lc v*(m+1)+ec v = bc v m := by
    unfold bc
    rw [Nat.add_mul]
    omega
  simpa only [T,he] using h

theorem finish (v : Variant) (L : List Bool) (n m : Nat) :
    run0 (table v) 2 (B (true::false::L) (S n m)) =
      some (B L (S (n+1) m)) := by
  cases v <;> rfl

theorem finishBlank (v : Variant) (n m : Nat) :
    run0 (table v) 2 (B [true] (S n m)) =
      some (B [] (S (n+1) m)) := by
  cases v <;> rfl

def ac (v : Variant) : Nat → Nat → Nat
  | 0,m => bc v m
  | k+1,m => ac v k m + pc (base v+k) + ac v k (m+2^k) + 2

theorem aux (v : Variant) (k m : Nat) (L : List Bool) :
    run0 (table v) (ac v k m)
      (B (false::(rep Z (base v+k)++L)) (T m)) =
      some (B L (S (base v+k) (m+2^k))) := by
  induction k generalizing m L with
  | zero => simpa [ac] using auxBase v m L
  | succ k ih =>
    have h1 := ih m (Z++L)
    have he : rep Z (base v+k)++(Z++L) =
        rep Z (base v+(k+1))++L := by
      rw [← List.append_assoc,rep_snoc,show base v+(k+1)=base v+k+1 by omega]
      rfl
    rw [he] at h1
    have h2 := prepare v (base v+k) (m+2^k) (false::false::L) rfl
    have h3 := ih (m+2^k) (true::false::L)
    have h4 := finish v L (base v+k) (m+2^k+2^k)
    have h23 : run0 (table v) (pc (base v+k)+ac v k (m+2^k))
        (B (Z++L) (S (base v+k) (m+2^k))) =
        some (B (true::false::L) (S (base v+k) (m+2^k+2^k))) := join0 h2 h3
    have h := join0 (join0 h1 h23) h4
    have hn : base v+k+1=base v+(k+1) := by omega
    have hm : m+2^k+2^k=m+2^(k+1) := by rw [Nat.pow_succ]; omega
    simpa only [ac,Nat.add_assoc,hn,hm] using h

-- The closed section is B with its head on the lone leftmost 1.
def rootN (v : Variant) (k : Nat) : Nat := base v+k

def suffixCount : Nat → Nat
  | 0 => 0
  | k+1 => suffixCount k + 2^(k+1)

-- cycle starts at k=0 with n=1, m=1, not n=1,m=0.
def seedTime : Variant → Nat
  | .left => 10
  | .right => 12
  | .cycle => 54

def startSuffix : Variant → Nat
  | .left => 0
  | .right => 0
  | .cycle => 1

def actualFamily (v : Variant) (k : Nat) : Z0 :=
  B [true] (S (rootN v k) (startSuffix v+suffixCount k))

def actualEpoch (v : Variant) (k : Nat) : Nat :=
  2+pc (rootN v (k+1))+ac v (k+1) (startSuffix v+suffixCount k)

theorem seed (v : Variant) :
    run0 (table v) (seedTime v) ⟨0,[],[]⟩ = some (actualFamily v 0) := by
  cases v <;> rfl

theorem growth (v : Variant) (k : Nat) :
    run0 (table v) (actualEpoch v k) (actualFamily v k) =
      some (actualFamily v (k+1)) := by
  have h1 := finishBlank v (rootN v k) (startSuffix v+suffixCount k)
  have hn : rootN v k+1 = rootN v (k+1) := by unfold rootN; omega
  rw [hn] at h1
  have h2 := prepare v (rootN v (k+1)) (startSuffix v+suffixCount k) [] rfl
  have h3 := aux v (k+1) (startSuffix v+suffixCount k) [true]
  have h := join0 (join0 h1 h2) h3
  simpa only [actualEpoch,actualFamily,rootN,suffixCount,Nat.add_assoc] using h


theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (actualFamily v) (seedTime v) (actualEpoch v)
    (seed v) (by intro k; unfold actualEpoch; omega) (growth v) m hm

#print axioms never

#print axioms aux
#print axioms growth
#print axioms seed

namespace R5
def table : PartialMachine := BB6.Agent32Raw30OneREZeroLBR567.table .left
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREZeroLBR567.never .left m hm
#print axioms never
end R5

namespace R6
def table : PartialMachine := BB6.Agent32Raw30OneREZeroLBR567.table .right
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREZeroLBR567.never .right m hm
#print axioms never
end R6

namespace R7
def table : PartialMachine := BB6.Agent32Raw30OneREZeroLBR567.table .cycle
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREZeroLBR567.never .cycle m hm
#print axioms never
end R7

end BB6.Agent32Raw30OneREZeroLBR567
