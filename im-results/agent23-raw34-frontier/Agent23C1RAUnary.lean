import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1RA.Unary

def p : PartialMachine := table [21,18,22,15,11,8,16,23,18,19,0,3]
def U (k : Nat) : List Bool := rep [true] k
def cfg (a b c : Nat) : Z0 := ⟨3,[false]++U a++[false]++U b,U c⟩

theorem first6 (k : Nat) (L R : List Bool) :
 run0 p 6 ⟨3,[false]++U (k+5)++[false]++L,R⟩ = some ⟨1,U (k+2)++[false]++L,[false,true,true,true]++R⟩ := by rfl

theorem bstep (L R : List Bool) : run0 p 1 ⟨1,[true]++L,R⟩=some ⟨1,L,[true]++R⟩ := by rfl

theorem dstep (L R : List Bool) : run0 p 1 ⟨3,[true]++L,[true]++R⟩=some ⟨3,[true,true]++L,R⟩ := by rfl

theorem dsweep (k : Nat) (L R : List Bool) : run0 p k ⟨3,[true]++L,U k++R⟩=some ⟨3,[true]++U k++L,R⟩ := by
 simpa only [U,List.nil_append,Nat.one_mul] using sweepR p 3 [true] [] [true] [true] 1 (by intro L R; exact dstep L R) k L R

theorem return_delim (k : Nat) (L R : List Bool) : run0 p (k+1) ⟨3,[true]++L,U k++[false]++R⟩=some ⟨3,[false]++U (k+1)++L,R⟩ := by
 have h := dsweep k L ([false]++R)
 have g : run0 p 1 ⟨3,[true]++U k++L,[false]++R⟩=some ⟨3,[false]++U (k+1)++L,R⟩ := by
   simp only [U,rep,List.append_assoc]
   rfl
 have H := join0 h g
 simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

theorem return_blank (k : Nat) (L : List Bool) : run0 p (k+1) ⟨3,[true]++L,U k⟩=some ⟨3,[false]++U (k+1)++L,[]⟩ := by
 have h := dsweep k L []
 simp only [List.append_nil] at h
 have g : run0 p 1 ⟨3,[true]++U k++L,[]⟩=some ⟨3,[false]++U (k+1)++L,[]⟩ := by
   simp only [U,rep,List.append_assoc]
   rfl
 exact join0 h g

theorem sweepB (k : Nat) (L R : List Bool) : run0 p k ⟨1,U k++L,R⟩=some ⟨1,L,U k++R⟩ := by
 simpa only [U,List.nil_append,Nat.one_mul] using sweepL p 1 [] [] [true] [true] 1 (by intro L R; exact bstep L R) k L R

theorem mid (k b c : Nat) : run0 p (k+8) (cfg (k+5) b c)=some ⟨1,[false]++U b,U (k+2)++[false]++U (c+3)⟩ := by
 have h := first6 k (U b) (U c)
 have g := sweepB (k+2) ([false]++U b) ([false,true,true,true]++U c)
 simp only [List.append_assoc] at h g
 have H := join0 h g
 rw [show 6+(k+2)=k+8 by omega] at H
 simpa only [cfg,U,rep,show c+3=c+1+1+1 by omega,List.append_assoc,List.cons_append,List.nil_append] using H

theorem oneTurn (R : List Bool) : run0 p 8 ⟨1,[false,true],[true,true]++R⟩=some ⟨3,[true,false,true],[true,true]++R⟩ := by rfl

theorem twoTurn (R : List Bool) : run0 p 20 ⟨1,[false,true,true],[true,true]++R⟩=some ⟨3,[true,false,true],[true,true,true,true]++R⟩ := by rfl

theorem oneLarge (k c : Nat) : run0 p (2*k+19) (cfg (k+5) 1 c)=some (cfg (k+3) 1 (c+3)) := by
 have h := mid k 1 c
 have g := oneTurn (U k++[false]++U (c+3))
 have H := join0 h (by simpa only [U,rep,List.append_assoc,List.cons_append,List.nil_append,show k+2=k+1+1 by omega] using g)
 have j := return_delim (k+2) [false,true] (U (c+3))
 simp only [U,rep,List.append_assoc,List.cons_append,List.nil_append,show k+2=k+1+1 by omega] at H j
 have A := join0 H j
 rw [show k+8+8+(k+2+1)=2*k+19 by omega] at A
 simpa only [cfg,U,rep,List.append_assoc,show k+3=k+2+1 by omega,List.cons_append,List.nil_append] using A

theorem twoLarge (k c : Nat) : run0 p (2*k+33) (cfg (k+5) 2 c)=some (cfg (k+5) 1 (c+3)) := by
 have h := mid k 2 c
 have g := twoTurn (U k++[false]++U (c+3))
 have H := join0 h (by simpa only [U,rep,List.append_assoc,List.cons_append,List.nil_append,show k+2=k+1+1 by omega] using g)
 have j := return_delim (k+4) [false,true] (U (c+3))
 simp only [U,rep,List.append_assoc,List.cons_append,List.nil_append,show k+4=k+1+1+1+1 by omega] at H j
 have A := join0 H j
 rw [show k+8+20+(k+4+1)=2*k+33 by omega] at A
 simpa only [cfg,U,rep,List.append_assoc,show k+5=k+4+1 by omega,show k+4=k+1+1+1+1 by omega,List.cons_append,List.nil_append] using A

theorem threeStart (R : List Bool) : run0 p 8 ⟨3,[false,true,true,true,false,true],R⟩=some ⟨3,[true,false,true,true],[true,true]++R⟩ := by rfl

theorem fourStart (R : List Bool) : run0 p 32 ⟨3,[false,true,true,true,true,false,true],R⟩=some ⟨3,[true,false,true],[true,true,true,true,true,true]++R⟩ := by rfl

theorem three (c : Nat) : run0 p (c+11) (cfg 3 1 c)=some (cfg (c+3) 2 0) := by
 have h := threeStart (U c)
 have j := return_blank (c+2) [false,true,true]
 have H := join0 h (by simpa only [U,rep,List.cons_append,List.nil_append,show c+2=c+1+1 by omega] using j)
 rw [show 8+(c+2+1)=c+11 by omega] at H
 simpa only [cfg,U,rep,show c+3=c+2+1 by omega,List.append_assoc,List.cons_append,List.nil_append] using H

theorem four (c : Nat) : run0 p (c+39) (cfg 4 1 c)=some (cfg (c+7) 1 0) := by
 have h := fourStart (U c)
 have j := return_blank (c+6) [false,true]
 have H := join0 h (by simpa only [U,rep,List.cons_append,List.nil_append,show c+6=c+1+1+1+1+1+1 by omega] using j)
 rw [show 32+(c+6+1)=c+39 by omega] at H
 simpa only [cfg,U,rep,show c+7=c+6+1 by omega,List.append_assoc,List.cons_append,List.nil_append] using H

inductive Section where
 | one (k c : Nat)
 | two (k c : Nat)
 deriving DecidableEq

def Section.conf : Section → Z0
 | .one k c => cfg (k+3) 1 c
 | .two k c => cfg (k+5) 2 c

def Section.good : Section → Prop
 | .one 0 c => 3≤c
 | _ => True

def Section.next : Section → Section
 | .one 0 c => .two (c-2) 0
 | .one 1 c => .one (c+4) 0
 | .one (k+2) c => .one k (c+3)
 | .two k c => .one (k+2) (c+3)

def Section.cost : Section → Nat
 | .one 0 c => c+11
 | .one 1 c => c+39
 | .one (k+2) _ => 2*k+19
 | .two k _ => 2*k+33

theorem good_next (s : Section) (h : s.good) : s.next.good := by
 cases s with
 | two k c => trivial
 | one k c =>
   cases k with
   | zero => trivial
   | succ k => cases k with
     | zero => trivial
     | succ k => cases k with
       | zero => simp [Section.next,Section.good]
       | succ k => trivial

theorem next_run (s : Section) (h : s.good) : run0 p s.cost s.conf = some s.next.conf := by
 cases s with
 | two k c => simpa only [Section.cost,Section.conf,Section.next,show k+2+3=k+5 by omega] using twoLarge k c
 | one k c =>
   cases k with
   | zero =>
     have hc : 3≤c := h
     simpa only [Section.cost,Section.conf,Section.next,show c-2+5=c+3 by omega] using three c
   | succ k => cases k with
     | zero => simpa only [Section.cost,Section.conf,Section.next,show c+4+3=c+7 by omega] using four c
     | succ k => simpa only [Section.cost,Section.conf,Section.next,show k+1+1+3=k+5 by omega] using oneLarge k c

theorem positive (s : Section) : 0<s.cost := by
 cases s with
 | two k c => simp [Section.cost]
 | one k c => cases k with
   | zero => simp [Section.cost]
   | succ k => cases k with
     | zero => simp [Section.cost]
     | succ k => simp [Section.cost]

def family : Nat → Section
 | 0 => .one 1 0
 | n+1 => (family n).next

theorem family_good (n : Nat) : (family n).good := by
 induction n with
 | zero => trivial
 | succ n ih => exact good_next _ ih

theorem entry : run0 p 19 ⟨0,[],[]⟩=some (family 0).conf := by decide +kernel

theorem period (n : Nat) : run0 p (family n).cost (family n).conf = some (family (n+1)).conf := next_run _ (family_good n)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => (family n).conf) 19 (fun n => (family n).cost) entry (fun n => positive (family n)) period m hm

#print axioms period
#print axioms never
end BB6.Agent23C1RA.Unary
