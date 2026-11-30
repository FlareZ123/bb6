import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30ZeroLDOneRDGrowth
open BB6Coverage BB6Coverage.Agent31Pump

-- 1RB1RE1RC1LE0RD0LD1LB1RD1LC1RF---0RA
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def O (n : Nat) := rep [true] n
def P (n : Nat) := rep [true,true,false] n

theorem oadd (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    change true::O (a+b) = true::(O a ++ O b)
    rw [ih]
theorem o3 (n : Nat) : rep [true,true,true] n = O (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega, oadd]
    change true::true::true::rep [true,true,true] n = true::true::true::O (3*n)
    rw [ih]

def cfg (a b c : Nat) : Z0 :=
  F ([true,true,false] ++ P b ++ O (2*a+2) ++ [false])
    ([true,false] ++ O (2*c+1))

-- Literal finite computations; L and R are arbitrary untouched tails.
theorem mStart (L R : List Bool) :
    run0 table 7 (F ([true,true,false] ++ L) ([true,false] ++ R)) =
      some (C L ([true,true,true,false,true] ++ R)) := by rfl
theorem mC (L R : List Bool) :
    run0 table 5 (C ([true,true,false] ++ L) R) =
      some (C L ([true,true,true] ++ R)) := by rfl
theorem mTurn (L R : List Bool) :
    run0 table 5 (C ([true,true,true] ++ L) R) =
      some (F ([true,true] ++ L) (true::R)) := by rfl
theorem mEdge (R : List Bool) :
    run0 table 5 (C [true,true,false] R) =
      some (C [] ([true,true,true] ++ R)) := by rfl
theorem mDStart (R : List Bool) :
    run0 table 1 (C [] (true::R)) = some (D [true,false] R) := by rfl
theorem mD (L R : List Bool) :
    run0 table 1 (D (true::L) (true::R)) =
      some (D (true::true::L) R) := by rfl
theorem mDStop (L R : List Bool) :
    run0 table 1 (D (true::L) (false::R)) =
      some (D (false::true::L) R) := by rfl
theorem mDF (L R : List Bool) :
    run0 table 3 (D ([false,true,true] ++ L) R) =
      some (F ([true,true] ++ L) (true::R)) := by rfl
theorem mF (L R : List Bool) :
    run0 table 3 (F (true::L) ([true,true,true] ++ R)) =
      some (F ([true,true,true,false] ++ L) R) := by rfl
theorem mFinish (L R : List Bool) :
    run0 table 7 (F ([true,true,true,false] ++ L) ([true,false] ++ R)) =
      some (F ([true,true,false] ++ L) ([true,false,true] ++ R)) := by rfl
theorem mEnd (L : List Bool) :
    run0 table 11 (F (true::L) []) =
      some (F ([true,true,true,false] ++ L) [true]) := by rfl
theorem mEndFinish (L : List Bool) :
    run0 table 7 (F ([true,true,true,false] ++ L) [true]) =
      some (F ([true,true,false] ++ L) [true,false,true]) := by rfl

theorem leftPhase (a b c : Nat) :
    run0 table (7+5*b) (cfg a b c) =
      some (C (O (2*a+2) ++ [false])
        (O (3*b+3) ++ [false] ++ O (2*c+2))) := by
  let R := [true,true,true,false,true] ++ O (2*c+1)
  have h1 := mStart (P b ++ O (2*a+2) ++ [false]) (O (2*c+1))
  have h2 := sweepL table 2 [] [] [true,true,false] [true,true,true] 5
    (by intro L R; rfl) b (O (2*a+2) ++ [false]) R
  change run0 table (5*b) (C (P b ++ (O (2*a+2) ++ [false])) R) =
    some (C (O (2*a+2) ++ [false]) (rep [true,true,true] b ++ R)) at h2
  have h := join0 (by simpa only [List.append_assoc] using h1) h2
  rw [o3] at h
  have hr : O (3*b) ++ R = O (3*b+3) ++ [false] ++ O (2*c+2) := by
    rw [oadd (3*b) 3]
    simp only [List.append_assoc]
    rfl
  rw [hr] at h
  simpa only [cfg,List.append_assoc] using h

theorem rightPhase (n : Nat) (L R : List Bool) :
    run0 table (3*n) (F (true::L) (O (3*n) ++ R)) =
      some (F (true::(P n ++ L)) R) := by
  have h := sweepR table 5 [true] [] [true,true,true] [true,true,false] 3
    (by intro L R; rfl) n L R
  rw [o3] at h
  exact h

theorem more (a b c : Nat) :
    run0 table (8*b+22) (cfg (a+1) b c) =
      some (cfg a b (c+1)) := by
  let R := O (3*b+3) ++ [false] ++ O (2*c+2)
  let L := O (2*a+2) ++ [false]
  have h1 := leftPhase (a+1) b c
  have h2 := mTurn (O (2*a+1) ++ [false]) R
  have hl : O (2*(a+1)+2) ++ [false] =
      [true,true,true] ++ (O (2*a+1) ++ [false]) := by
    rw [show 2*(a+1)+2=3+(2*a+1) by omega,oadd]
    rfl
  rw [hl] at h1
  have h12 := join0 h1 h2
  have hleft : [true,true] ++ (O (2*a+1) ++ [false]) = true::L := by
    rfl
  have hright : true::R = O (3*(b+1)) ++ ([true,false] ++ O (2*c+2)) := by
    dsimp [R]
    rw [show 3*(b+1)=3*b+3 by omega]
    have hs : true::O (3*b+3) = O (3*b+3) ++ [true] := by
      exact (rep_snoc [true] (3*b+3)).symm
    change (true::O (3*b+3)) ++ [false] ++ O (2*c+2) = _
    rw [hs]
    simp only [List.append_assoc]
    rfl
  rw [hleft,hright] at h12
  have h3 := rightPhase (b+1) L ([true,false] ++ O (2*c+2))
  have h123 := join0 h12 h3
  have h4 := mFinish (P b ++ L) (O (2*c+2))
  have h := join0 h123 h4
  rw [show 7+5*b+5+3*(b+1)+7=8*b+22 by omega] at h
  unfold cfg
  rw [show 2*(c+1)+1=(2*c+2)+1 by omega]
  simpa only [cfg,L,List.append_assoc,O,rep,List.cons_append,List.nil_append] using h

theorem dPhase (n : Nat) (R : List Bool) :
    run0 table n (D [true,false] (O n ++ R)) =
      some (D (O (n+1) ++ [false]) R) := by
  have h := sweepR table 3 [true] [] [true] [true] 1
    (by intro L R; rfl) n [false] R
  simpa only [D,Nat.one_mul,O,rep,List.cons_append,List.nil_append] using h

theorem toPure (b c : Nat) :
    run0 table (8*b+22) (cfg 0 b c) =
      some (F (O (3*b+6) ++ [false]) (O (2*c+3))) := by
  let R := O (3*b+3) ++ [false] ++ O (2*c+2)
  have h1 := leftPhase 0 b c
  have h12 := join0 h1 (mEdge R)
  have hr : [true,true,true] ++ R =
      true::(O (3*b+5) ++ [false] ++ O (2*c+2)) := by
    change [true,true,true] ++ (O (3*b+3) ++ [false] ++ O (2*c+2)) = _
    rw [show 3*b+5=(3*b+3)+1+1 by omega]
    rfl
  rw [hr] at h12
  have h123 := join0 h12 (mDStart (O (3*b+5) ++ [false] ++ O (2*c+2)))
  have h4 := dPhase (3*b+5) ([false] ++ O (2*c+2))
  have h1234 := join0 (by simpa only [List.append_assoc] using h123) h4
  have h5 := mDStop (O (3*b+5) ++ [false]) (O (2*c+2))
  have h12345 := join0 h1234 h5
  have h6 := mDF (O (3*b+4) ++ [false]) (O (2*c+2))
  have h := join0 h12345 h6
  rw [show 7+5*b+5+1+(3*b+5)+1+3=8*b+22 by omega] at h
  exact h

theorem reset (u v : Nat) :
    run0 table (8*(2*v+1)+22+3*(2*u+1)+18) (cfg 0 (2*v+1) (3*u)) =
      some (cfg (3*(v+1)) (2*u+1) 0) := by
  let L := O (2*(3*(v+1))+2) ++ [false]
  have h1 := toPure (2*v+1) (3*u)
  have hl : O (3*(2*v+1)+6) ++ [false] = true::L := by
    rw [show 3*(2*v+1)+6=2*(3*(v+1))+2+1 by omega]
    rfl
  rw [hl,show 2*(3*u)+3=3*(2*u+1) by omega] at h1
  have h2 := rightPhase (2*u+1) L []
  have h12 := join0 h1 (by simpa only [List.append_nil] using h2)
  have h3 := mEnd (P (2*u+1) ++ L)
  have h123 := join0 h12 h3
  have h4 := mEndFinish (P (2*u+1) ++ L)
  have h := join0 h123 h4
  rw [show 8*(2*v+1)+22+3*(2*u+1)+11+7=
    8*(2*v+1)+22+3*(2*u+1)+18 by omega] at h
  simpa only [cfg,L,List.append_assoc,O,rep,Nat.mul_zero,Nat.zero_add,List.cons_append,List.nil_append] using h

theorem drain (a b c : Nat) :
    run0 table ((8*b+22)*a) (cfg a b c) = some (cfg 0 b (c+a)) := by
  induction a generalizing c with
  | zero => simp [run0]
  | succ a ih =>
    have h := join0 (more a b c) (ih (c+1))
    rw [show c+1+a=c+(a+1) by omega] at h
    rw [Nat.mul_succ,Nat.add_comm ((8*b+22)*a)]
    exact h

def returnSection (u v : Nat) := cfg (3*u) (2*v+1) 0
def cost (u v : Nat) :=
  (8*(2*v+1)+22)*(3*u) + (8*(2*v+1)+22+3*(2*u+1)+18)

theorem epoch (u v : Nat) :
    run0 table (cost u v) (returnSection u v) = some (returnSection (v+1) u) := by
  have h1 := drain (3*u) (2*v+1) 0
  rw [Nat.zero_add] at h1
  have h := join0 h1 (reset u v)
  exact h

def orbit : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => ((orbit n).2+1,(orbit n).1)
def family (n : Nat) := returnSection (orbit n).1 (orbit n).2
theorem entry : run0 table 52 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 52 (fun n => cost (orbit n).1 (orbit n).2) entry
    (by intro n; unfold cost; omega)
    (by intro n; exact epoch (orbit n).1 (orbit n).2) m hm

#print axioms epoch
#print axioms never
end BB6.Agent32Raw30ZeroLDOneRDGrowth
