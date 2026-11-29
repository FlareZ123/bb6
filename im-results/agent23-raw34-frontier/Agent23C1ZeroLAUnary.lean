import Agent23C1ZeroLABinary
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
open BB6.Agent23C1ZeroLA.Binary (bits bits_succ bits_add)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLA.Unary

inductive V where | a | b

def p : V → PartialMachine
 | .a => table [21,14,22,24,11,2,16,23,0,13,17,25]
 | .b => table [21,14,22,25,11,2,16,23,17,24,0,12]
def mid : V → Fin 6 | .a => 5 | .b => 4
def marker : List Bool := [false,true]
def tail : List Bool := [false,true,true,true]

theorem aSweep (v : V) (n : Nat) (L R : List Bool) :
    run0 (p v) n ⟨0,bits true n++L,R⟩ = some ⟨0,L,bits true n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 (p v) 1 ⟨0,true::(bits true n++L),R⟩ =
        some ⟨0,bits true n++L,true::R⟩ := by cases v <;> rfl
    have H := join0 h1 (ih (true::R))
    change run0 (p v) (1+n) ⟨0,true::(bits true n++L),R⟩ =
      some ⟨0,L,bits true n++(bits true 1++R)⟩ at H
    rw [show 1+n=n+1 by omega,← List.append_assoc,← bits_add] at H
    exact H

theorem enter (v : V) (l R : List Bool) (hl : l.headD false = false) :
    run0 (p v) 3 ⟨0,l,true::true::true::R⟩ =
      some ⟨mid v,true::false::true::true::l.tail,R⟩ := by
  cases v <;> cases l with
  | nil => rfl
  | cons b l => cases b <;> first | rfl | contradiction

theorem pre (v : V) (b : Nat) (l R : List Bool) (hl : l.headD false = false) :
    run0 (p v) (b+5) ⟨0,l,bits true (b+3)++false::R⟩ =
      some ⟨3,bits true (b+1)++false::true::true::l.tail,true::R⟩ := by
  have h1 := enter v l (bits true b++false::R) hl
  have h2 := sweepR (p v) (mid v) [true] [] [true] [true] 1
    (by intro L R; cases v <;> rfl) b (false::true::true::l.tail) (false::R)
  simp only [List.nil_append,List.cons_append,Nat.one_mul] at h2
  have h3 : run0 (p v) 2 ⟨mid v,true::(bits true b++false::true::true::l.tail),false::R⟩ =
      some ⟨3,true::(bits true b++false::true::true::l.tail),true::R⟩ := by cases v <;> rfl
  have H := join0 (join0 h1 h2) h3
  change run0 (p v) (b+5) ⟨0,l,bits true (b+3)++false::R⟩ = _
  rw [show b+3=3+b by omega,bits_add true 3 b,List.append_assoc,bits_succ,List.cons_append]
  rw [show 3+b+2=b+5 by omega] at H
  exact H

theorem dFinish (v : V) (m : Nat) (L : List Bool) :
    run0 (p v) (m+3) ⟨3,true::L,bits true m⟩ =
      some ⟨0,bits true m++L,marker⟩ := by
  have h1 := sweepR (p v) 3 [true] [] [true] [true] 1
    (by intro L R; cases v <;> rfl) m L []
  simp only [List.nil_append,List.cons_append,List.append_nil,Nat.one_mul] at h1
  have h2 : run0 (p v) 3 ⟨3,true::(bits true m++L),[]⟩ =
      some ⟨0,bits true m++L,marker⟩ := by cases v <;> rfl
  exact join0 h1 h2

theorem phase (v : V) (b m : Nat) (l : List Bool) (hl : l.headD false = false) :
    run0 (p v) (2*b+2*m+10) ⟨0,l,bits true (b+3)++false::bits true m⟩ =
      some ⟨0,false::true::true::l.tail,bits true (b+m+1)++marker⟩ := by
  have h1 := pre v b l (bits true m) hl
  have h2 := dFinish v (m+1) (bits true b++false::true::true::l.tail)
  rw [bits_succ,List.cons_append] at h1
  have H := join0 h1 h2
  rw [← List.append_assoc,← bits_add true (m+1) b,show m+1+b=b+m+1 by omega] at H
  have h3 := aSweep v (b+m+1) (false::true::true::l.tail) marker
  have H := join0 H h3
  rw [show b+5+(m+1+3)+(b+m+1)=2*b+2*m+10 by omega] at H
  exact H

theorem inner (v : V) (b : Nat) (L : List Bool) :
    run0 (p v) (2*b+12) ⟨0,false::L,bits true (b+3)++marker⟩ =
      some ⟨0,false::true::true::L,bits true (b+2)++marker⟩ := by
  have h := phase v b 1 (false::L) (by rfl)
  rw [show 2*b+2*1+10=2*b+12 by omega,show b+1+1=b+2 by omega] at h
  exact h

theorem finish (v : V) (L : List Bool) :
    run0 (p v) 6 ⟨0,false::L,[true,true,false,true]⟩ = some ⟨0,true::L,tail⟩ := by
  cases v <;> rfl

def reduceCost : Nat → Nat
 | 0 => 6
 | b+1 => 2*b+12+reduceCost b

theorem reduce (v : V) (b : Nat) (L : List Bool) :
    run0 (p v) (reduceCost b) ⟨0,false::L,bits true (b+2)++marker⟩ =
      some ⟨0,bits true (2*b+1)++L,tail⟩ := by
  induction b generalizing L with
  | zero => exact finish v L
  | succ b ih =>
    have h1 := inner v b L
    have h2 := ih (true::true::L)
    have H := join0 h1 h2
    change run0 (p v) (2*b+12+reduceCost b) ⟨0,false::L,bits true (b+1+2)++marker⟩ =
      some ⟨0,bits true (2*(b+1)+1)++L,tail⟩
    rw [show b+1+2=b+3 by omega,show 2*(b+1)+1=(2*b+1)+2 by omega,bits_add true (2*b+1) 2,List.append_assoc]
    exact H

def base (n : Nat) : Z0 := ⟨0,[],bits true (n+3)++tail⟩
def period (n : Nat) := 2*n+16+reduceCost (n+2)+(2*n+7)

theorem growthBase (v : V) (n : Nat) :
    run0 (p v) (period n) (base n) = some (base (2*n+4)) := by
  have h1 := phase v n 3 [] (by rfl)
  have h2 := reduce v (n+2) [true,true]
  have H := join0 h1 h2
  rw [← show bits true 2 = [true,true] by rfl,← bits_add true (2*(n+2)+1) 2,show 2*(n+2)+1+2=2*n+7 by omega] at H
  have h3 := aSweep v (2*n+7) [] tail
  rw [List.append_nil] at h3
  have H := join0 H h3
  rw [show 2*n+2*3+10=2*n+16 by omega] at H
  exact H

def index : Nat → Nat
 | 0 => 0
 | n+1 => 2*index n+4

theorem first (v : V) : run0 (p v) 36 ⟨0,[],[]⟩ = some (base 0) := by cases v <;> decide +kernel

theorem growth (v : V) (n : Nat) :
    run0 (p v) (period (index n)) (base (index n)) = some (base (index (n+1))) := growthBase v (index n)

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (fun n => base (index n)) 36 (fun n => period (index n))
    (first v) (by intro n; unfold period; omega) (growth v) m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroLA.Unary
