import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Nested2016
open BB6Coverage BB6Coverage.Agent31Pump

-- 1RB1RE1RC1LE0RD0LB1LB---1RA0RF0RB0LD
-- D1 is the unique missing transition.
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def P (n : Nat) : List Bool := rep [true,false] n
def W (n : Nat) : List Bool := rep [true,true] n
-- R(a,b) = 11 (01)^a 000 (10)^b 0, in nearest-first order.
def R (a b : Nat) : List Bool := [true] ++ P (a+1) ++ [false,false] ++ P b ++ [false]

theorem rightOne (L U : List Bool) :
    run0 table 2 ⟨4,[false]++L,[true,false]++U⟩ =
      some ⟨4,[false]++[true,true]++L,U⟩ := rfl

theorem leftOne (L U : List Bool) :
    run0 table 4 ⟨4,[true,true]++L,[true]++U⟩ =
      some ⟨4,L,[true]++[true,false]++U⟩ := rfl

theorem prep (a b : Nat) (ha : 0<a) (Z : List Bool) :
    run0 table (5+2*a) ⟨4,false::Z,R a b⟩ =
      some ⟨4,false :: (W a ++ false::true::true::Z),[false,false] ++ P b ++ [false]⟩ := by
  cases a with
  | zero => omega
  | succ a =>
    have h : run0 table 5 ⟨4,false::Z,R (a+1) b⟩ =
        some ⟨4,[false,false,true,true]++Z,P (a+1) ++ [false,false] ++ P b ++ [false]⟩ := by rfl
    have g := sweepR table 4 [false] [] [true,false] [true,true] 2 (by
      intro L U; exact rightOne L U) (a+1) (false::true::true::Z) ([false,false] ++ P b ++ [false])
    have g' : run0 table (2*(a+1)) ⟨4,[false,false,true,true]++Z,P (a+1) ++ [false,false] ++ P b ++ [false]⟩ =
        some ⟨4,false :: (W (a+1) ++ false::true::true::Z),[false,false] ++ P b ++ [false]⟩ := by
      simpa only [P,W,List.nil_append,List.cons_append,List.singleton_append,List.append_assoc] using g
    exact join0 h g'

theorem mid5 (L U : List Bool) :
    run0 table 5 ⟨4,false::L,false::false::true::false::U⟩ =
      some ⟨4,true::true::L,true::false::false::U⟩ := rfl

theorem inner (a b : Nat) (ha : 0<a) (Z : List Bool) :
    run0 table (6*a+14) ⟨4,false::Z,R a (b+1)⟩ =
      some ⟨4,false::true::true::Z,R a b⟩ := by
  have h := prep a (b+1) ha Z
  have g := mid5 (W a ++ false::true::true::Z) (P b ++ [false])
  have h' : run0 table (5+2*a) ⟨4,false::Z,R a (b+1)⟩ =
      some ⟨4,false :: (W a ++ false::true::true::Z),false::false::true::false::(P b ++ [false])⟩ := by
    simpa only [P,rep,List.cons_append,List.nil_append,List.append_assoc] using h
  have hg := join0 h' g
  have k := sweepL table 4 [] [true] [true,true] [true,false] 4 (by
    intro L U; exact leftOne L U) (a+1) (false::true::true::Z) ([false,false] ++ P b ++ [false])
  have k' : run0 table (4*(a+1)) ⟨4,true::true::(W a ++ false::true::true::Z),true::false::false::(P b ++ [false])⟩ =
      some ⟨4,false::true::true::Z,R a b⟩ := by
    simpa only [W,P,R,rep,List.nil_append,List.cons_append,List.singleton_append,List.append_assoc] using k
  have hk := join0 hg k'
  rw [show 5+2*a+5+4*(a+1)=6*a+14 by omega] at hk
  exact hk

-- Each inner return transfers one alternating right block into a pair of left ones.
theorem drain (a b j : Nat) (ha : 0<a) :
    run0 table ((6*a+14)*b) ⟨4,false::W j,R a b⟩ =
      some ⟨4,false::W (b+j),R a 0⟩ := by
  induction b generalizing j with
  | zero => simp [run0]
  | succ b ih =>
    have h : run0 table (6*a+14) ⟨4,false::W j,R a (b+1)⟩ =
        some ⟨4,false::W (j+1),R a b⟩ := inner a b ha (W j)
    have g := ih (j+1)
    have hg := join0 h g
    rw [Nat.mul_succ,Nat.add_comm ((6*a+14)*b) (6*a+14)]
    rw [show b+1+j=b+(j+1) by omega]
    exact hg

theorem mid8 (L : List Bool) :
    run0 table 8 ⟨4,false::L,[false,false,false]⟩ =
      some ⟨4,true::true::true::L,[true,false]⟩ := rfl

theorem Wshift (a : Nat) (L : List Bool) : true::(W a ++ L) = W a ++ true::L := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [W,rep,List.cons_append,List.nil_append] at ih ⊢; rw [ih]

theorem cross3 (L U : List Bool) :
    run0 table 3 ⟨4,true::false::L,true::U⟩ =
      some ⟨1,false::L,true::false::U⟩ := rfl

theorem back3 (L U : List Bool) :
    run0 table 3 ⟨1,false::L,true::false::U⟩ =
      some ⟨4,L,true::false::false::U⟩ := rfl

-- Empty right counter: extend the tape and swap the counters.
theorem finish (a j : Nat) (ha : 0<a) :
    run0 table (6*a+4*j+27) ⟨4,false::W j,R a 0⟩ =
      some ⟨4,[],R j (a+1)⟩ := by
  have h := prep a 0 ha (W j)
  have h' : run0 table (5+2*a) ⟨4,false::W j,R a 0⟩ =
      some ⟨4,false :: (W a ++ false::true::true::W j),[false,false,false]⟩ := h
  have g := mid8 (W a ++ false::true::true::W j)
  have hg := join0 h' g
  rw [Wshift a (false::true::true::W j)] at hg
  have k := sweepL table 4 [] [true] [true,true] [true,false] 4 (by
    intro L U; exact leftOne L U) (a+1) (true::false::true::true::W j) [false]
  have k' : run0 table (4*(a+1)) ⟨4,true::true::(W a ++ true::false::true::true::W j),[true,false]⟩ =
      some ⟨4,true::false::true::true::W j,true::(P (a+1) ++ [false])⟩ := by
    simpa only [W,P,rep,List.nil_append,List.cons_append,List.singleton_append,List.append_assoc] using k
  have hgk := join0 hg k'
  have hc := cross3 (true::true::W j) (P (a+1) ++ [false])
  have hb := back3 (true::true::W j) (P (a+1) ++ [false])
  have hcb := join0 hc hb
  have hpre := join0 hgk hcb
  have z := sweepL table 4 [] [true] [true,true] [true,false] 4 (by
    intro L U; exact leftOne L U) (j+1) [] ([false,false] ++ P (a+1) ++ [false])
  have z' : run0 table (4*(j+1)) ⟨4,true::true::W j,true::false::false::(P (a+1) ++ [false])⟩ =
      some ⟨4,[],R j (a+1)⟩ := by
    simpa only [W,P,R,rep,List.nil_append,List.cons_append,List.singleton_append,List.append_nil,List.append_assoc] using z
  have hf := join0 hpre z'
  rw [show 5+2*a+8+4*(a+1)+(3+3)+4*(j+1)=6*a+4*j+27 by omega] at hf
  exact hf

def cost (a b : Nat) : Nat := (6*a+14)*b + (6*a+4*b+27)

theorem pad (n : Nat) (hn : 0<n) (U : List Bool) :
    run0 table n ⟨4,[],U⟩ = run0 table n ⟨4,[false],U⟩ := by
  cases n with
  | zero => omega
  | succ n => rfl

-- The section map is total on positive pairs: (a,b) -> (b,a+1).
theorem section_return (a b : Nat) (ha : 0<a) :
    run0 table (cost a b) ⟨4,[],R a b⟩ = some ⟨4,[],R b (a+1)⟩ := by
  rw [pad (cost a b) (by unfold cost; omega)]
  have h := drain a b 0 ha
  have g := finish a b ha
  simpa only [cost,W,rep,Nat.add_zero] using join0 h g

def pair : Nat → Nat × Nat
  | 0 => (4,5)
  | n+1 => ((pair n).2,(pair n).1+1)

theorem pair_pos (n : Nat) : 0<(pair n).1 ∧ 0<(pair n).2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pair]; omega

def family (n : Nat) : Z0 := ⟨4,[],R (pair n).1 (pair n).2⟩

theorem entry : run0 table 934 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 934 (fun n => cost (pair n).1 (pair n).2) entry _ _ m hm
  · intro n; unfold cost; omega
  · intro n; simpa only [family,pair] using section_return (pair n).1 (pair n).2 (pair_pos n).1

#print axioms section_return
#print axioms never
end BB6.Agent32Raw30Nested2016
