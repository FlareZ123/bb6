import SweepPumping
import Raw34Plan

open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1LBCode18Growth

def p : PartialMachine := table [21,3,22,18,11,15,16,23,7,8,0,14]
def u (n : Nat) := rep [true] n
def b (n : Nat) := u n ++ [false]
def cfg (L R : List Bool) : Z0 := ⟨3,false::L,R⟩

theorem u_add (a b : Nat) : u (a+b) = u a ++ u b := by
  induction a with
  | zero => simp [u,rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    simp only [u,rep,List.cons_append,List.nil_append] at ih ⊢
    rw [ih]

-- D scanning a marked cell: shift right through an arbitrary unary run.
theorem rightSweep (n : Nat) (L R : List Bool) :
    run0 p n ⟨3,true::L,u n ++ R⟩ = some ⟨3,true::(u n ++ L),R⟩ := by
  have H := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) n L R
  simpa only [u,List.nil_append,List.cons_append,List.append_nil,Nat.one_mul] using H

theorem popRight (n : Nat) (L R : List Bool) :
    run0 p (n+2) ⟨3,[true,false] ++ L,[true] ++ u n ++ [false] ++ R⟩ =
      some (cfg (b (n+2) ++ L) R) := by
  have H := rightSweep (n+1) (false::L) (false::R)
  have H2 : run0 p 1 ⟨3,true::(u (n+1) ++ false::L),false::R⟩ =
      some (cfg (b (n+2) ++ L) R) := by
    simp only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc]
    rfl
  have J := join0 H H2
  simpa only [u,rep,List.cons_append,List.nil_append,List.append_assoc,show n+1+1=n+2 by omega] using J

-- a >= 3: pop the first right run, retaining a-2 marks in the next left run.
theorem large (c : Nat) (L R : List Bool) :
    run0 p (c+9) (cfg ([true,true,true] ++ L) (b c ++ R)) =
      some (cfg (b (c+2) ++ true::L) R) := by
  have H : run0 p 7 (cfg ([true,true,true] ++ L) (b c ++ R)) =
      some ⟨3,[true,false,true] ++ L,[true] ++ b c ++ R⟩ := by rfl
  have J := join0 H (popRight c (true::L) R)
  simpa only [b,List.append_assoc,show 7+(c+2)=c+9 by omega] using J

theorem largeEmpty (L : List Bool) :
    run0 p 9 (cfg ([true,true,true] ++ L) []) = some (cfg (b 2 ++ true::L) []) := by rfl

-- a=1 and next run nonempty: pop the first right run.
theorem one (c : Nat) (L R : List Bool) :
    run0 p (c+11) (cfg ([true,false,true] ++ L) (b c ++ R)) =
      some (cfg (b (c+2) ++ true::L) R) := by
  have H : run0 p 9 (cfg ([true,false,true] ++ L) (b c ++ R)) =
      some ⟨3,[true,false,true] ++ L,[true] ++ b c ++ R⟩ := by rfl
  have J := join0 H (popRight c (true::L) R)
  simpa only [b,List.append_assoc,show 9+(c+2)=c+11 by omega] using J

-- Right run ending at the infinite blank tape, rather than a stored delimiter.
theorem popLast (n : Nat) (L : List Bool) :
    run0 p (n+2) ⟨3,[true,false] ++ L,[true] ++ u n⟩ =
      some (cfg (b (n+2) ++ L) []) := by
  have H := rightSweep (n+1) (false::L) []
  have H2 : run0 p 1 ⟨3,true::(u (n+1) ++ false::L),[]⟩ =
      some (cfg (b (n+2) ++ L) []) := by
    simp only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc]
    rfl
  have J := join0 H H2
  simpa only [u,rep,List.cons_append,List.nil_append,List.append_assoc,List.append_nil,show n+1+1=n+2 by omega] using J

theorem largeLast (c : Nat) (L : List Bool) :
    run0 p (c+9) (cfg ([true,true,true] ++ L) (u c)) =
      some (cfg (b (c+2) ++ true::L) []) := by
  have H : run0 p 7 (cfg ([true,true,true] ++ L) (u c)) =
      some ⟨3,[true,false,true] ++ L,[true] ++ u c⟩ := by rfl
  have J := join0 H (popLast c (true::L))
  simpa only [show 7+(c+2)=c+9 by omega] using J

-- a=2, b>=4: remove 3 marks in the second run and push 3 to right.
theorem twoLarge (L R : List Bool) :
    run0 p 15 (cfg ([true,true,false,true,true,true,true] ++ L) R) =
      some (cfg ([true,true,false,true] ++ L) ([true,true,true] ++ R)) := by rfl

theorem twoThreeLarge (L R : List Bool) :
    run0 p 19 (cfg ([true,true,false,true,true,true,false,true,true,true,true] ++ L) R) =
      some (cfg ([true,true,false,true] ++ L) ([true,false,true,false,true,true,true] ++ R)) := by rfl

theorem twoThreeOne (L R : List Bool) :
    run0 p 19 (cfg ([true,true,false,true,true,true,false,true,false,true] ++ L) R) =
      some (cfg ([true,true,false,true,true] ++ L) ([true,false,true,true,true] ++ R)) := by rfl

theorem twoTwo (L R : List Bool) :
    run0 p 9 (cfg ([true,true,false,true,true,false] ++ L) R) =
      some (cfg ([true,false,true] ++ L) ([true,true,true] ++ R)) := by rfl

-- a=2, b=1: merge the next left run with a new mark, pop the right run.
theorem twoOne (c : Nat) (L R : List Bool) :
    run0 p (c+17) (cfg ([true,true,false,true,false,true] ++ L) (b c ++ R)) =
      some (cfg (b (c+4) ++ [true,true] ++ L) R) := by
  have H : run0 p 13 (cfg ([true,true,false,true,false,true] ++ L) (b c ++ R)) =
      some ⟨3,[true,false,true,true] ++ L,[true,true,true] ++ b c ++ R⟩ := by rfl
  have H2 := popRight (c+2) (true::true::L) R
  have J := join0 H H2
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc,show 13+(c+2+2)=c+17 by omega,show c+2+2=c+4 by omega] using J

theorem drain (k a c : Nat) (L R : List Bool) :
    run0 p (15*k) (cfg (b 2 ++ b (3*k+a+1) ++ L) (u c ++ R)) =
      some (cfg (b 2 ++ b (a+1) ++ L) (u (3*k+c) ++ R)) := by
  induction k generalizing c with
  | zero => simp [run0]
  | succ k ih =>
    have H := twoLarge (u (3*k+a) ++ false::L) (u c ++ R)
    have H' : run0 p 15 (cfg (b 2 ++ b (3*(k+1)+a+1) ++ L) (u c ++ R)) =
      some (cfg (b 2 ++ b (3*k+a+1) ++ L) (u (3+c) ++ R)) := by
      rw [show 3*(k+1)+a+1=4+(3*k+a) by omega,show 3*k+a+1=1+(3*k+a) by omega,u_add 3 c]
      simp only [b,u_add,List.append_assoc]
      simp only [u_add,List.append_assoc] at H
      simpa only [u,rep,List.cons_append,List.nil_append,List.append_assoc] using H
    have J := join0 H' (ih (3+c))
    simpa only [show 15+15*k=15*(k+1) by omega,show 3*k+(3+c)=3*(k+1)+c by omega] using J

theorem largeM (k c : Nat) (L R : List Bool) :
    run0 p (c+9) (cfg (b (k+3) ++ L) (b c ++ R)) =
      some (cfg (b (c+2) ++ b (k+1) ++ L) R) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using large c (u k ++ false::L) R

theorem largeLastM (k c : Nat) (L : List Bool) :
    run0 p (c+9) (cfg (b (k+3) ++ L) (u c)) =
      some (cfg (b (c+2) ++ b (k+1) ++ L) []) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using largeLast c (u k ++ false::L)

theorem largeEmptyM (k : Nat) (L : List Bool) :
    run0 p 9 (cfg (b (k+3) ++ L) []) = some (cfg (b 2 ++ b (k+1) ++ L) []) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using largeEmpty (u k ++ false::L)

theorem oneM (c d : Nat) (L R : List Bool) :
    run0 p (c+11) (cfg (b 1 ++ b (d+1) ++ L) (b c ++ R)) =
      some (cfg (b (c+2) ++ b (d+1) ++ L) R) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using one c (u d ++ false::L) R

theorem twoThreeLargeM (n : Nat) (L R : List Bool) :
    run0 p 19 (cfg (b 2 ++ b 3 ++ b (n+4) ++ L) R) =
      some (cfg (b 2 ++ b (n+1) ++ L) (b 1 ++ b 1 ++ u 3 ++ R)) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using twoThreeLarge (u n ++ false::L) R

theorem twoThreeOneM (d : Nat) (L R : List Bool) :
    run0 p 19 (cfg (b 2 ++ b 3 ++ b 1 ++ b (d+1) ++ L) R) =
      some (cfg (b 2 ++ b (d+2) ++ L) (b 1 ++ u 3 ++ R)) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using twoThreeOne (u d ++ false::L) R

theorem twoTwoM (d : Nat) (L R : List Bool) :
    run0 p 9 (cfg (b 2 ++ b 2 ++ b d ++ L) R) =
      some (cfg (b 1 ++ b (d+1) ++ L) (u 3 ++ R)) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using twoTwo (b d ++ L) R

theorem twoOneM (c d : Nat) (L R : List Bool) :
    run0 p (c+17) (cfg (b 2 ++ b 1 ++ b (d+1) ++ L) (b c ++ R)) =
      some (cfg (b (c+4) ++ b (d+2) ++ L) R) := by
  simpa only [b,u,rep,List.cons_append,List.nil_append,List.append_assoc] using twoOne c (u d ++ false::L) R

theorem u_b (x y : Nat) : u x ++ b y = b (x+y) := by
  unfold b
  rw [← List.append_assoc,← u_add]

theorem b_app (n : Nat) (R : List Bool) : b n ++ R = u n ++ false::R := by
  simp only [b,List.append_assoc,List.cons_append,List.nil_append]

-- Four short outer phases, each leaving the arbitrary suffix L untouched.
theorem phase1 (n : Nat) (L : List Bool) :
    run0 p (18*n+100)
      (cfg (b 5 ++ b 1 ++ b (3*n+7) ++ b 1 ++ b 3 ++ L) []) =
      some (cfg (b 5 ++ b (3*n+10) ++ b 2 ++ b 3 ++ L) []) := by
  have h1 := largeEmptyM 2 (b 1 ++ b (3*n+7) ++ b 1 ++ b 3 ++ L)
  have h2 := twoThreeOneM (3*n+6) (b 1 ++ b 3 ++ L) []
  have h3 := drain (n+2) 1 1 (b 1 ++ b 3 ++ L) (false::u 3)
  rw [show 3*(n+2)+1+1=3*n+8 by omega,show 3*(n+2)+1=3*n+7 by omega] at h3
  rw [← b_app (3*n+7) (u 3)] at h3
  have h4 := twoTwoM 1 (b 3 ++ L) (b (3*n+7) ++ u 3)
  have h5 := oneM (3*n+10) 1 (b 3 ++ L) (u 3)
  have h6 := largeLastM (3*n+9) 3 (b 2 ++ b 3 ++ L)
  rw [show 3*n+6+1=3*n+7 by omega,show 3*n+6+2=3*n+8 by omega] at h2
  rw [show 3*n+9+3=3*n+10+2 by omega,show 3*n+9+1=3*n+10 by omega] at h6
  rw [← List.append_assoc (u 3) (b (3*n+7)) (u 3),u_b,show 3+(3*n+7)=3*n+10 by omega] at h4
  simp only [List.append_assoc,List.append_nil] at h1 h2 h3 h4 h5 h6
  have J := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  simpa only [List.append_assoc,show 9+19+15*(n+2)+9+(3*n+10+11)+(3+9)=18*n+100 by omega] using J

theorem phase2 (n : Nat) (L : List Bool) :
    run0 p (18*n+104)
      (cfg (b 5 ++ b (3*n+10) ++ b 2 ++ b 3 ++ L) []) =
      some (cfg (b 5 ++ b 1 ++ b (3*n+9) ++ b 3 ++ b 3 ++ L) []) := by
  have h1 := largeEmptyM 2 (b (3*n+10) ++ b 2 ++ b 3 ++ L)
  have h2 := twoThreeLargeM (3*n+6) (b 2 ++ b 3 ++ L) []
  have h3 := drain (n+2) 0 1 (b 2 ++ b 3 ++ L) (false::(b 1 ++ u 3))
  rw [show 3*(n+2)+0+1=3*n+7 by omega] at h3
  rw [← b_app (3*n+7) (b 1 ++ u 3)] at h3
  have h4 := twoOneM (3*n+7) 1 (b 3 ++ L) (b 1 ++ u 3)
  have h5 := largeM (3*n+8) 1 (b 3 ++ b 3 ++ L) (u 3)
  have h6 := largeLastM 0 3 (b (3*n+9) ++ b 3 ++ b 3 ++ L)
  rw [show 3*n+6+4=3*n+10 by omega,show 3*n+6+1=3*n+7 by omega] at h2
  rw [show 3*n+8+3=3*n+7+4 by omega,show 3*n+8+1=3*n+9 by omega] at h5
  simp only [List.append_assoc,List.append_nil] at h1 h2 h3 h4 h5 h6
  have J := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  simpa only [List.append_assoc,show 9+19+15*(n+2)+(3*n+7+17)+(1+9)+(3+9)=18*n+104 by omega] using J

theorem phase3 (n : Nat) (L : List Bool) :
    run0 p (18*n+112)
      (cfg (b 5 ++ b 1 ++ b (3*n+9) ++ b 3 ++ b 3 ++ L) []) =
      some (cfg (b 5 ++ b (3*n+12) ++ b 4 ++ b 3 ++ L) []) := by
  have h1 := largeEmptyM 2 (b 1 ++ b (3*n+9) ++ b 3 ++ b 3 ++ L)
  have h2 := twoThreeOneM (3*n+8) (b 3 ++ b 3 ++ L) []
  have h3 := drain (n+3) 0 1 (b 3 ++ b 3 ++ L) (false::u 3)
  rw [show 3*(n+3)+0+1=3*n+10 by omega,← b_app (3*n+10) (u 3)] at h3
  have h4 := twoOneM (3*n+10) 2 (b 3 ++ L) (u 3)
  have h5 := largeLastM (3*n+11) 3 (b 4 ++ b 3 ++ L)
  rw [show 3*n+8+1=3*n+9 by omega,show 3*n+8+2=3*n+10 by omega] at h2
  rw [show 3*n+11+3=3*n+10+4 by omega,show 3*n+11+1=3*n+12 by omega] at h5
  simp only [List.append_assoc,List.append_nil] at h1 h2 h3 h4 h5
  have J := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [List.append_assoc,show 9+19+15*(n+3)+(3*n+10+17)+(3+9)=18*n+112 by omega] using J

theorem phase4 (n : Nat) (L : List Bool) :
    run0 p (18*n+146)
      (cfg (b 5 ++ b (3*n+12) ++ b 4 ++ b 3 ++ L) []) =
      some (cfg (b 5 ++ b 1 ++ b (3*n+10) ++ b 1 ++ b 3 ++ b 4 ++ L) []) := by
  have h1 := largeEmptyM 2 (b (3*n+12) ++ b 4 ++ b 3 ++ L)
  have h2 := twoThreeLargeM (3*n+8) (b 4 ++ b 3 ++ L) []
  have h3 := drain (n+2) 2 1 (b 4 ++ b 3 ++ L) (false::(b 1 ++ u 3))
  rw [show 3*(n+2)+2+1=3*n+9 by omega,show 3*(n+2)+1=3*n+7 by omega,← b_app (3*n+7) (b 1 ++ u 3)] at h3
  have h4 := twoThreeLargeM 0 (b 3 ++ L) (b (3*n+7) ++ b 1 ++ u 3)
  have h5 := twoOneM 1 2 L (b 1 ++ b (3*n+10) ++ b 1 ++ u 3)
  have h6 := largeM 2 1 (b 4 ++ L) (b (3*n+10) ++ b 1 ++ u 3)
  have h7 := largeM 0 (3*n+10) (b 3 ++ b 4 ++ L) (b 1 ++ u 3)
  have h8 := largeM (3*n+9) 1 (b 1 ++ b 3 ++ b 4 ++ L) (u 3)
  have h9 := largeLastM 0 3 (b (3*n+10) ++ b 1 ++ b 3 ++ b 4 ++ L)
  rw [show 3*n+8+4=3*n+12 by omega,show 3*n+8+1=3*n+9 by omega] at h2
  rw [show 3*n+9+3=3*n+10+2 by omega,show 3*n+9+1=3*n+10 by omega] at h8
  have hr : u 3 ++ (b (3*n+7) ++ b 1 ++ u 3) = b (3*n+10) ++ b 1 ++ u 3 := by
    rw [← List.append_assoc,← List.append_assoc,u_b,show 3+(3*n+7)=3*n+10 by omega]
  simp only [List.append_assoc] at hr h4
  rw [hr] at h4
  simp only [List.append_assoc,List.append_nil] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have J := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9
  simpa only [List.append_assoc,show 9+19+15*(n+2)+19+(1+17)+(1+9)+(3*n+10+9)+(1+9)+(3+9)=18*n+146 by omega] using J

def family (n : Nat) : Z0 :=
  cfg (b 5 ++ b 1 ++ b (3*n+7) ++ b 1 ++ b 3 ++ rep (b 4) n ++ b 5 ++ b 3 ++ u 1) []

theorem initial : run0 p 920 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel

theorem period (n : Nat) : run0 p (72*n+462) (family n) = some (family (n+1)) := by
  let L := rep (b 4) n ++ b 5 ++ b 3 ++ u 1
  have h1 := phase1 n L
  have h2 := phase2 n L
  have h3 := phase3 n L
  have h4 := phase4 n L
  have J := join0 (join0 (join0 h1 h2) h3) h4
  simpa only [family,L,rep,List.append_assoc,show 3*(n+1)+7=3*n+10 by omega,
    show 18*n+100+(18*n+104)+(18*n+112)+(18*n+146)=72*n+462 by omega] using J

theorem positive (n : Nat) : 0 < 72*n+462 := by omega
#print axioms initial
#print axioms period
#print axioms positive
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 920 (fun n => 72*n+462) initial positive period m hm
#print axioms never
end BB6.Agent23C1LBCode18Growth
