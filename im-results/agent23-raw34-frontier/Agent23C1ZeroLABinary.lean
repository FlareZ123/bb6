import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLA.Binary

inductive V where | triple | pair

def p : V → PartialMachine
 | .triple => table [21,18,22,9,11,2,16,23,19,4,14,0]
 | .pair => table [21,18,22,9,11,2,16,23,14,7,0,15]
def guard : List Bool := [false,false,true,false]
def bits (b : Bool) (n : Nat) : List Bool := rep [b] n

theorem bits_succ (b : Bool) (n : Nat) : bits b (n+1) = b :: bits b n := rfl
theorem bits_add (b : Bool) (m n : Nat) : bits b (m+n) = bits b m ++ bits b n := by
  induction m with
  | zero => simp [bits,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega, bits_succ, ih, bits_succ]; rfl

theorem advance (v : V) (l R : List Bool) (hl : l.headD false = false) :
    run0 (p v) 1 ⟨0,l,true::R⟩ = some ⟨1,true::true::l.tail,R⟩ := by
  cases v <;> cases l with
  | nil => rfl
  | cons b l => cases b <;> first | rfl | contradiction

theorem scan (v : V) (n : Nat) (l : List Bool) (hl : l.headD false = false) :
    run0 (p v) (n+1) ⟨0,l,bits true n++guard⟩ =
      some ⟨1,false::(bits false n++true::l.tail),[false,true,false]⟩ := by
  cases n with
  | zero =>
    cases v <;> cases l with
    | nil => rfl
    | cons b l => cases b <;> first | rfl | contradiction
  | succ n =>
    have h1 := advance v l (bits true n++guard) hl
    have h2 := sweepR (p v) 1 [true] [] [true] [false] 1
      (by intro L R; cases v <;> rfl) n (true::l.tail) guard
    have h3 : run0 (p v) 1 ⟨1,true::(bits false n++true::l.tail),guard⟩ =
        some ⟨1,false::false::(bits false n++true::l.tail),[false,true,false]⟩ := by cases v <;> rfl
    simp only [List.nil_append,List.cons_append,Nat.one_mul] at h2
    have h2' : run0 (p v) n ⟨1,true::true::l.tail,bits true n++guard⟩ =
        some ⟨1,true::(bits false n++true::l.tail),guard⟩ := h2
    have H := join0 (join0 h1 h2') h3
    simpa only [bits_succ,List.cons_append,show 1+n+1=n+1+1 by omega] using H

theorem setTriple (n : Nat) (l : List Bool) (hl : l.headD false = false) :
    run0 (p .triple) (n+12) ⟨0,l,bits true n++guard⟩ =
      some ⟨0,bits false n++true::l.tail,guard⟩ := by
  have h := scan .triple n l hl
  have ht (L : List Bool) : run0 (p .triple) 11 ⟨1,false::L,[false,true,false]⟩ =
      some ⟨0,L,guard⟩ := by rfl
  have H := join0 h (ht (bits false n++true::l.tail))
  simpa only [show n+1+11=n+12 by omega] using H

theorem setPair (n : Nat) (l : List Bool) (hl : l.headD false = false) :
    run0 (p .pair) (n+15) ⟨0,l,bits true (n+1)++guard⟩ =
      some ⟨0,true::(bits false n++true::l.tail),guard⟩ := by
  have h := scan .pair (n+1) l hl
  have ht (L : List Bool) : run0 (p .pair) 13 ⟨1,false::false::L,[false,true,false]⟩ =
      some ⟨0,true::L,guard⟩ := by rfl
  rw [bits_succ,List.cons_append] at h
  have H := join0 h (ht (bits false n++true::l.tail))
  simpa only [bits_succ,List.cons_append,show n+1+1+13=n+15 by omega] using H

theorem popTriple (L R : List Bool) :
    run0 (p .triple) 3 ⟨0,true::false::false::L,R⟩ = some ⟨0,L,true::true::true::R⟩ := by rfl
theorem popTripleEnd (R : List Bool) :
    run0 (p .triple) 3 ⟨0,[true],R⟩ = some ⟨0,[],true::true::true::R⟩ := by rfl
theorem popPair (L R : List Bool) :
    run0 (p .pair) 2 ⟨0,true::false::L,R⟩ = some ⟨0,L,true::true::R⟩ := by rfl
theorem popPairEnd (R : List Bool) :
    run0 (p .pair) 2 ⟨0,[true],R⟩ = some ⟨0,[],true::true::R⟩ := by rfl

def tripleCost : Nat → Nat
 | 0 => 0
 | k+1 => tripleCost k + (3*k+12) + tripleCost k + 3

theorem drainTriple (k : Nat) (L : List Bool) :
    run0 (p .triple) (tripleCost k) ⟨0,bits false (3*k)++L,guard⟩ =
      some ⟨0,L,bits true (3*k)++guard⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (false::false::false::L)
    have h2' := setTriple (3*k) (false::false::false::L) (by rfl)
    have h3 := ih (true::false::false::L)
    have h4 := popTriple L (bits true (3*k)++guard)
    have H := join0 (join0 (join0 h1 h2') h3) h4
    change run0 (p .triple) (tripleCost k + (3*k+12) + tripleCost k + 3)
      ⟨0,bits false (3*(k+1))++L,guard⟩ = some ⟨0,L,bits true (3*(k+1))++guard⟩
    rw [show 3*(k+1)=3*k+3 by omega,bits_add false (3*k) 3,List.append_assoc]
    rw [show 3*k+3=3+3*k by omega,bits_add true 3 (3*k),List.append_assoc]
    exact H

def pairCost : Nat → Nat
 | 0 => 0
 | k+1 => pairCost k + (2*k+16) + 2 + pairCost k + 2

theorem pairBits (b : Bool) (n : Nat) : bits b (2*(n+1)) = b::b::bits b (2*n) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,bits_succ,bits_succ]

theorem drainPair (k : Nat) (L : List Bool) :
    run0 (p .pair) (pairCost k) ⟨0,bits false (2*k)++L,bits true 2++guard⟩ =
      some ⟨0,L,bits true (2*(k+1))++guard⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (false::false::L)
    have h2 := setPair (2*k+1) (false::false::L) (by rfl)
    rw [show 2*k+1+1=2*(k+1) by omega,bits_succ false (2*k)] at h2
    have h3 := popPair (bits false (2*k)++true::false::L) guard
    have h4 := ih (true::false::L)
    have h5 := popPair L (bits true (2*(k+1))++guard)
    have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
    change run0 (p .pair) (pairCost k+(2*k+16)+2+pairCost k+2)
      ⟨0,bits false (2*(k+1))++L,bits true 2++guard⟩ = some ⟨0,L,bits true (2*(k+1+1))++guard⟩
    rw [show 2*(k+1)=2*k+2 by omega,bits_add false (2*k) 2,List.append_assoc]
    rw [pairBits true (k+1),List.cons_append,List.cons_append]
    rw [show 2*k+1+15=2*k+16 by omega] at H
    exact H

def family (v : V) (n : Nat) : Z0 :=
  ⟨0,[],bits true (match v with | .triple => 3*(n+1) | .pair => 2*(n+2))++guard⟩
def cost (v : V) (n : Nat) : Nat := match v with
  | .triple => 3*(n+1)+12+tripleCost (n+1)+3
  | .pair => 2*(n+1)+16+2+pairCost (n+1)+2

def entry : V → Nat | .triple => 17 | .pair => 42

theorem first (v : V) : run0 (p v) (entry v) ⟨0,[],[]⟩ = some (family v 0) := by
  cases v <;> decide +kernel

theorem growth (v : V) (n : Nat) : run0 (p v) (cost v n) (family v n) = some (family v (n+1)) := by
  cases v with
  | triple =>
    have h1 := setTriple (3*(n+1)) [] (by rfl)
    have h2 := drainTriple (n+1) [true]
    have h3 := popTripleEnd (bits true (3*(n+1))++guard)
    have H := join0 (join0 h1 h2) h3
    change run0 (p .triple) (3*(n+1)+12+tripleCost (n+1)+3)
      ⟨0,[],bits true (3*(n+1))++guard⟩ = some ⟨0,[],bits true (3*(n+1+1))++guard⟩
    rw [show 3*(n+1+1)=3+3*(n+1) by omega,bits_add true 3 (3*(n+1)),List.append_assoc]
    exact H
  | pair =>
    have h1 := setPair (2*(n+1)+1) [] (by rfl)
    rw [show 2*(n+1)+1+1=2*(n+2) by omega,bits_succ false (2*(n+1))] at h1
    have h2 := popPair (bits false (2*(n+1))++[true]) guard
    have h3 := drainPair (n+1) [true]
    have h4 := popPairEnd (bits true (2*(n+1+1))++guard)
    have H := join0 (join0 (join0 h1 h2) h3) h4
    change run0 (p .pair) (2*(n+1)+16+2+pairCost (n+1)+2)
      ⟨0,[],bits true (2*(n+2))++guard⟩ = some ⟨0,[],bits true (2*(n+1+2))++guard⟩
    rw [show 2*(n+1)+1+15=2*(n+1)+16 by omega] at H
    rw [show n+1+2=n+1+1+1 by omega,pairBits true (n+1+1),List.cons_append,List.cons_append]
    exact H

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (family v) (entry v) (cost v) (first v)
    (by intro n; cases v <;> simp [cost] <;> omega) (growth v) m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroLA.Binary
