import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43Raw54ZeroLCGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- 1RB---_1RC0RB_0RD0RF_1LD0LE_0LC0LA_1RA0RC -/
def p : PartialMachine := FAR.fromCodes [7,24,11,5,13,21,14,16,8,0,3,9]
abbrev A (L R : List Bool) : Z0 := ⟨0,L,R⟩
abbrev B (L R : List Bool) : Z0 := ⟨1,L,R⟩
abbrev C (L R : List Bool) : Z0 := ⟨2,L,R⟩
abbrev D (L R : List Bool) : Z0 := ⟨3,L,R⟩
abbrev E (L R : List Bool) : Z0 := ⟨4,L,R⟩
abbrev F : List Bool := [false]
abbrev T : List Bool := [true]
abbrev FF : List Bool := [false,false]
abbrev TT : List Bool := [true,true]
abbrev FTF : List Bool := [false,true,false]

theorem oneB (L R : List Bool) : run0 p 1 (B (T++L) (T++R)) = some (B (T++F++L) R) := by rfl

theorem oneD (L R : List Bool) : run0 p 1 (D (F++L) R) = some (D L (T++R)) := by rfl

theorem twoD (L R : List Bool) : run0 p 2 (D (FF++L) R) = some (D L (TT++R)) := by rfl

theorem clearCF (k : Nat) (L : List Bool) :
    run0 p (2*k) (C ((rep TT k).headD false::L) (rep TT k).tail) =
      some (C (F++rep FF k++L) []) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h : run0 p 2 (C ((rep TT (k+1)).headD false::L) (rep TT (k+1)).tail) =
        some (C ((rep TT k).headD false::FF++L) (rep TT k).tail) := by rfl
    have hh := join0 h (ih (FF++L))
    rw [show 2*(k+1)=2+2*k by omega]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep FF k) FF L,rep_snoc FF k] using hh

/-- The rightmost even run is increased by two, while the intervening
    marker and the left zero run are preserved for the return phase. -/
theorem prep (y k : Nat) (L R : List Bool) (hR : R.headD false = false) (ht : R.tail = rep TT k) :
    run0 p (y+4*k+7) (A (FTF++L) (rep T (y+1)++R)) =
      some (E (rep F (y+1)++TT++F++L) (F++rep TT (k+1))) := by
  have h0 : run0 p 1 (A (FTF++L) (rep T (y+1)++R)) = some (B (T++TT++F++L) (rep T y++R)) := by rfl
  have h1 : run0 p y (B (T++TT++F++L) (rep T y++R)) =
      some (B (T++rep F y++TT++F++L) R) := by
    simpa only [List.append_assoc,List.nil_append,Nat.one_mul] using
      sweepR p 1 T [] T F 1 oneB y (TT++F++L) R
  have h2 : run0 p 1 (B (T++rep F y++TT++F++L) R) =
      some (B (F++rep F (y+1)++TT++F++L) (rep TT k)) := by
    change some (B (R.headD false::false::rep F y++TT++F++L) R.tail) = _
    rw [hR,ht]; rfl
  have h3 : run0 p 1 (B (F++rep F (y+1)++TT++F++L) (rep TT k)) =
      some (C ((rep TT k).headD false::T++rep F (y+1)++TT++F++L) (rep TT k).tail) := by rfl
  have h4 : run0 p (2*k) (C ((rep TT k).headD false::T++rep F (y+1)++TT++F++L) (rep TT k).tail) =
      some (C (F++rep FF k++T++rep F (y+1)++TT++F++L) []) := by
    simpa only [List.append_assoc,List.cons_append] using clearCF k (T++rep F (y+1)++TT++F++L)
  have h5 : run0 p 1 (C (F++rep FF k++T++rep F (y+1)++TT++F++L) []) =
      some (D (rep FF (k+1)++T++rep F (y+1)++TT++F++L) []) := by rfl
  have h6 : run0 p (2*(k+1)) (D (rep FF (k+1)++T++rep F (y+1)++TT++F++L) []) =
      some (D (T++rep F (y+1)++TT++F++L) (rep TT (k+1))) := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      sweepL p 3 [] [] FF TT 2 twoD (k+1) (T++rep F (y+1)++TT++F++L) []
  have h7 : run0 p 1 (D (T++rep F (y+1)++TT++F++L) (rep TT (k+1))) =
      some (E (rep F (y+1)++TT++F++L) (F++rep TT (k+1))) := by rfl
  have hh := join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7
  simpa only [show 1+y+1+1+2*k+1+2*(k+1)+1=y+4*k+7 by omega] using hh

/-- For a leftmost run of at least two ones, transfer one of its
    bits into the left stack and add two to the rightmost run. -/
theorem transfer (y k : Nat) (L R : List Bool) (hR : R.headD false = false) (ht : R.tail = rep TT k) :
    run0 p (2*y+4*k+21) (A (FTF++L) (rep T (y+2)++R)) =
      some (A (FTF++T++L) (rep T (y+1)++F++rep TT (k+1))) := by
  have h0 := prep (y+1) k L R hR ht
  have h1 : run0 p 2 (E (rep F (y+2)++TT++F++L) (F++rep TT (k+1))) =
      some (D (rep F (y+2)++TT++F++L) (F++rep TT (k+1))) := by rfl
  have h2 : run0 p (y+2) (D (rep F (y+2)++TT++F++L) (F++rep TT (k+1))) =
      some (D (TT++F++L) (rep T (y+2)++F++rep TT (k+1))) := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using
      sweepL p 3 [] [] F T 1 oneD (y+2) (TT++F++L) (F++rep TT (k+1))
  have h3 : run0 p 2 (D (TT++F++L) (rep T (y+2)++F++rep TT (k+1))) =
      some (A (F++L) (FF++rep T (y+2)++F++rep TT (k+1))) := by rfl
  have h4 : run0 p 7 (A (F++L) (FF++rep T (y+2)++F++rep TT (k+1))) =
      some (A (FTF++T++L) (rep T (y+1)++F++rep TT (k+1))) := by rfl
  simpa only [show (y+1+4*k+7)+2+(y+2)+2+7=2*y+4*k+21 by omega] using
    join0 (join0 (join0 (join0 h0 h1) h2) h3) h4

/-- The final one in the first run is consumed; the doubled run is now
    the only right-hand block. -/
theorem final_bit (k : Nat) (L R : List Bool) (hR : R.headD false = false) (ht : R.tail = rep TT k) :
    run0 p (4*k+10) (A (FTF++L) (rep T 1++R)) =
      some (A (FTF++T++F++L) (rep TT (k+1))) := by
  have h0 := prep 0 k L R hR ht
  have h1 : run0 p 3 (E (rep F 1++TT++F++L) (F++rep TT (k+1))) =
      some (A (FTF++T++F++L) (rep TT (k+1))) := by rfl
  simpa only [Nat.zero_add,show 4*k+7+3=4*k+10 by omega] using join0 h0 h1

def cost : Nat → Nat → Nat
  | 0,k => 4*k+10
  | y+1,k => 2*y+4*k+21+cost y (k+1)

theorem cost_positive (y k : Nat) : 0 < cost y k := by
  cases y <;> simp [cost] <;> omega

theorem finish (y k : Nat) (L R : List Bool) (hR : R.headD false = false) (ht : R.tail = rep TT k) :
    run0 p (cost y k) (A (FTF++L) (rep T (y+1)++R)) =
      some (A (FTF++T++F++rep T y++L) (rep TT (k+y+1))) := by
  induction y generalizing k L R with
  | zero => simpa only [cost,rep,List.append_nil,List.nil_append,Nat.add_zero] using final_bit k L R hR ht
  | succ y ih =>
    have h0 := transfer y k L R hR ht
    have h1 := ih (k+1) (T++L) (F++rep TT (k+1)) (by rfl) (by rfl)
    have h1' : run0 p (cost y (k+1)) (A (FTF++T++L) (rep T (y+1)++F++rep TT (k+1))) =
        some (A (FTF++T++F++rep T y++(T++L)) (rep TT (k+1+y+1))) := by
      simpa only [List.append_assoc] using h1
    have hh := join0 h0 h1'
    rw [cost,show k+(y+1)+1=k+1+y+1 by omega]
    have hrep : rep T (y+1)++L = rep T y++(T++L) := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    simpa only [List.append_assoc,hrep] using hh

theorem rep_pair (n : Nat) : rep TT n = rep T (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [rep,ih]; rfl

def sect (n : Nat) (L : List Bool) := A (FTF++L) (rep TT (n+1))

theorem double (n : Nat) (L : List Bool) :
    run0 p (cost (2*n+1) 0) (sect n L) =
      some (sect (2*n+1) (T++F++rep T (2*n+1)++L)) := by
  have h := finish (2*n+1) 0 L [] (by rfl) (by rfl)
  simpa only [sect,rep_pair,List.append_nil,List.append_assoc,Nat.zero_add,show 2*(n+1)=2*n+1+1 by omega] using h

def count : Nat → Nat
  | 0 => 0
  | k+1 => 2*count k+1

def tail : Nat → List Bool
  | 0 => [true,false,true]
  | k+1 => T++F++rep T (2*count k+1)++tail k

def family (k : Nat) : Z0 := sect (count k) (tail k)

theorem seed : run0 p 24 (A [] []) = some (family 0) := by rfl

theorem growth (k : Nat) : run0 p (cost (2*count k+1) 0) (family k) = some (family (k+1)) := by
  simpa only [family,count,tail] using double (count k) (tail k)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 24 (fun k => cost (2*count k+1) 0) seed
    (fun _ => cost_positive _ _) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p :=
  Cover.leaf p (fun m hm => weighted_never B m (never m hm))

#print axioms double
#print axioms never
#print axioms cover
end BB6.Agent43Raw54ZeroLCGrowth
