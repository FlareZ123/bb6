import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREPacketGap
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

inductive Variant | LD8 | LF41 | LF42
open Variant

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => match v with
    | LD8 => some (some ⟨false,false,0⟩)
    | _ => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => match v with
    | LD8 => some (some ⟨true,false,3⟩)
    | _ => some (some ⟨true,false,5⟩)
  | 4,true => match v with
    | LD8 => some (some ⟨true,true,5⟩)
    | _ => some (some ⟨false,true,5⟩)
  | 5,false => match v with
    | LD8 => some (some ⟨true,true,0⟩)
    | _ => some (some ⟨true,false,0⟩)
  | 5,true => match v with
    | LD8 => some (some ⟨false,true,4⟩)
    | LF41 => some (some ⟨true,false,1⟩)
    | LF42 => some (some ⟨false,false,2⟩)
  | _,_ => none

def stride : Variant → Nat | LD8 => 2 | LF41 => 4 | LF42 => 6
def last : Variant → Nat | LD8 => 2 | LF41 => 4 | LF42 => 4
def special : Variant → Nat | LD8 => 11 | LF41 => 13 | LF42 => 15
def seedCost : Variant → Nat | LD8 => 27 | LF41 => 31 | LF42 => 33

def Z (n : Nat) := rep [false] n
def O (n : Nat) := rep [true] n
def E (n : Nat) := rep [true,true] (n+1)
def P (a : Nat) := false::O a
def rightWord (g n : Nat) (T : List Bool) := Z (3*g+1) ++ E n ++ T
def oddRight (n : Nat) (T : List Bool) := [false,false,false,true] ++ rep [true,true] n ++ T
def fiveRight (n : Nat) (T : List Bool) := Z 5 ++ E n ++ T
def initRight (n : Nat) (T : List Bool) := Z 8 ++ E n ++ T

inductive Tail : List Bool → Prop
  | nil : Tail []
  | short (n : Nat) {T : List Bool} : Tail T → Tail (rightWord 0 n T)
  | long (g n : Nat) {T : List Bool} : Tail T → Tail (Z (3*(g+1)) ++ E n ++ T)

inductive Stack : List Bool → Prop
  | bottom : Stack (P 5)
  | add (a : Nat) {S : List Bool} : Stack S → Stack (P (3*a+1) ++ S)

def Nonterminal (S : List Bool) : Prop :=
  ∃ (a : Nat) (K : List Bool), S = P (3*a+1) ++ K ∧ Stack K

theorem ntStack {S : List Bool} (h : Nonterminal S) : Stack S := by
  obtain ⟨a,K,rfl,hK⟩ := h
  exact Stack.add a hK

theorem ntUnits (n : Nat) (S : List Bool) (h : Nonterminal S) :
    Nonterminal (rep [false,true] n ++ S) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ⟨0,rep [false,true] n ++ S,rfl,ntStack ih⟩

inductive Good : Z0 → Prop
  | transfer (g n : Nat) {S T : List Bool} :
      Stack S → Tail T → Good ⟨0,P 2 ++ S,rightWord g n T⟩
  | empty {S : List Bool} : Stack S → Good ⟨0,P 2 ++ S,[]⟩
  | odd (a n : Nat) {S T : List Bool} :
      Stack S → Tail T → Good ⟨0,P (3*a+1) ++ S,oddRight n T⟩
  | five (n : Nat) {S T : List Bool} :
      Stack S → Tail T → Good ⟨0,S,fiveRight n T⟩
  | pop (g n : Nat) {S T : List Bool} :
      Stack S → Tail T → Good ⟨0,S,rightWord (g+1) n T⟩
  | initial (n : Nat) {T : List Bool} : Tail T → Good ⟨0,[],initRight n T⟩

def Return (v : Variant) (z : Z0) : Prop :=
  ∃ (k : Nat) (z' : Z0), 0 < k ∧ Good z' ∧ run0 (table v) k z = some z'

theorem prepend {v : Variant} {z z' : Z0} (k : Nat)
    (h : run0 (table v) k z = some z') (h' : Return v z') :
    Return v z := by
  obtain ⟨j,u,hj,hu,hr⟩ := h'
  exact ⟨k+j,u,by omega,hu,join0 h hr⟩

theorem repAdd (W : List Bool) (a b : Nat) :
    rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

theorem aSweep (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨0,O n ++ L,R⟩ = some ⟨0,L,Z n ++ R⟩ := by
  have H := sweepL (table v) 0 [] [] [true] [false] 1 (by intro L R; cases v <;> rfl) n L R
  simpa [O,Z] using H

theorem pairSweep (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (stride v*n) ⟨4,true::L,rep [true,true] n ++ R⟩ =
      some ⟨4,true::(rep [false,true] n ++ L),R⟩ := by
  have H := sweepR (table v) 4 [true] [] [true,true] [false,true] (stride v)
    (by intro L R; cases v <;> rfl) n L R
  simpa [List.append_assoc] using H

theorem finish1 (v : Variant) (S U : List Bool) :
    run0 (table v) (last v) ⟨4,true::S,false::U⟩ =
      some ⟨0,U.headD false::true::true::S,U.tail⟩ := by cases v <;> rfl

theorem finishEnd (v : Variant) (S : List Bool) :
    run0 (table v) (last v) ⟨4,true::S,[]⟩ =
      some ⟨0,false::true::true::S,[]⟩ := by cases v <;> rfl

theorem afterSweep (v : Variant) (S T : List Bool)
    (hs : Nonterminal S) (ht : Tail T) : Return v ⟨4,true::S,T⟩ := by
  cases ht with
  | nil =>
    exact ⟨last v,⟨0,P 2 ++ S,[]⟩,by cases v <;> decide,
      Good.empty (ntStack hs),finishEnd v S⟩
  | @short n T hT =>
    have h1 := finish1 v S (E n ++ T)
    have h2 := aSweep v 3 S (true::(rep [true,true] n ++ T))
    have hg : Good ⟨0,S,oddRight n T⟩ := by
      obtain ⟨a,K,hEq,hK⟩ := hs
      rw [hEq]
      exact Good.odd a n hK hT
    exact ⟨last v+3,⟨0,S,oddRight n T⟩,by omega,hg,join0 h1 h2⟩
  | @long g n T hT =>
    have h1 := finish1 v S (false::rightWord g n T)
    exact ⟨last v,⟨0,P 2 ++ S,rightWord g n T⟩,by cases v <;> decide,
      Good.transfer g n (ntStack hs) hT,h1⟩

theorem forward (v : Variant) (n : Nat) (K T : List Bool)
    (hK : Nonterminal K) (hT : Tail T) :
    Return v ⟨4,true::K,rep [true,true] n ++ T⟩ :=
  prepend (stride v*n) (pairSweep v n K T)
    (afterSweep v _ T (ntUnits n K hK) hT)

theorem popCore (v : Variant) (a : Nat) (S U : List Bool) :
    run0 (table v) (11+a) ⟨0,P a ++ S,[false,false,false,false] ++ U⟩ =
      some ⟨0,S,Z (a+3) ++ [true,true] ++ U⟩ := by
  have h1 : run0 (table v) 11 ⟨0,P a ++ S,[false,false,false,false] ++ U⟩ =
      some ⟨0,O a ++ S,[false,false,false,true,true] ++ U⟩ := by cases v <;> rfl
  have h2 := aSweep v a S ([false,false,false,true,true] ++ U)
  have H := join0 h1 h2
  simpa only [Z,repAdd,show rep [false] 3 = [false,false,false] from rfl,List.append_assoc,List.cons_append,List.nil_append] using H

theorem popEmpty (v : Variant) (a : Nat) (S : List Bool) :
    run0 (table v) (11+a) ⟨0,P a ++ S,[]⟩ =
      some ⟨0,S,Z (a+3) ++ [true,true]⟩ := by
  have h1 : run0 (table v) 11 ⟨0,P a ++ S,[]⟩ =
      some ⟨0,O a ++ S,[false,false,false,true,true]⟩ := by cases v <;> rfl
  have H := join0 h1 (aSweep v a S [false,false,false,true,true])
  simpa only [Z,repAdd,show rep [false] 3 = [false,false,false] from rfl,List.append_assoc,List.cons_append,List.nil_append] using H

theorem splitMod (g n : Nat) (T : List Bool) (hT : Tail T) :
    ∃ (U : List Bool) (m : Nat) (V : List Bool),
      rightWord (g+1) n T = [false,false,false,false] ++ U ∧
      [true,true] ++ U = E m ++ V ∧ Tail V := by
  cases g with
  | zero => exact ⟨E n ++ T,n+1,T,rfl,rfl,hT⟩
  | succ g =>
    exact ⟨Z (3*(g+1)) ++ E n ++ T,0,Z (3*(g+1)) ++ E n ++ T,
      rfl,rfl,Tail.long g n hT⟩

theorem popTop (v : Variant) (S U : List Bool) (m : Nat) (T : List Bool)
    (hs : Stack S) (ht : Tail T) (he : [true,true] ++ U = E m ++ T) :
    Return v ⟨0,P 2 ++ S,[false,false,false,false] ++ U⟩ := by
  have h := popCore v 2 S U
  have h' : run0 (table v) 13 ⟨0,P 2 ++ S,[false,false,false,false] ++ U⟩ =
      some ⟨0,S,fiveRight m T⟩ := by
    simpa only [fiveRight,List.append_assoc,he] using h
  exact ⟨13,⟨0,S,fiveRight m T⟩,by decide,Good.five m hs ht,h'⟩

theorem popStack (v : Variant) (S U : List Bool) (m : Nat) (T : List Bool)
    (hs : Stack S) (ht : Tail T) (he : [true,true] ++ U = E m ++ T) :
    Return v ⟨0,S,[false,false,false,false] ++ U⟩ := by
  cases hs with
  | bottom =>
    have h := popCore v 5 [] U
    have h' : run0 (table v) 16 ⟨0,P 5,[false,false,false,false] ++ U⟩ =
        some ⟨0,[],initRight m T⟩ := by
      simpa only [initRight,List.append_assoc,he,List.append_nil] using h
    exact ⟨16,⟨0,[],initRight m T⟩,by decide,Good.initial m ht,h'⟩
  | @add a S hS =>
    have h := popCore v (3*a+1) S U
    have h' : run0 (table v) (11+(3*a+1)) ⟨0,P (3*a+1) ++ S,[false,false,false,false] ++ U⟩ =
        some ⟨0,S,rightWord (a+1) m T⟩ := by
      simpa only [rightWord,List.append_assoc,he,show 3*(a+1)+1=3*a+1+3 by omega] using h
    exact ⟨11+(3*a+1),⟨0,S,rightWord (a+1) m T⟩,by omega,Good.pop a m hS ht,h'⟩

theorem returnA (v : Variant) (z : Z0) (hz : Good z) : Return v z := by
  cases hz with
  | @transfer g n S T hs ht =>
    cases g with
    | zero =>
      have h1 : run0 (table v) 3 ⟨0,P 2 ++ S,rightWord 0 n T⟩ =
          some ⟨4,true::(P 4 ++ S),rep [true,true] n ++ T⟩ := by cases v <;> rfl
      exact prepend 3 h1 (forward v n (P 4 ++ S) T ⟨1,S,rfl,hs⟩ ht)
    | succ g =>
      obtain ⟨U,m,V,hR,he,hV⟩ := splitMod g n T ht
      rw [hR]
      exact popTop v S U m V hs hV he
  | @empty S hs =>
    exact ⟨13,⟨0,S,fiveRight 0 []⟩,by decide,Good.five 0 hs Tail.nil,popEmpty v 2 S⟩
  | @odd a n S T hs ht =>
    have h1 : run0 (table v) 6 ⟨0,P (3*a+1) ++ S,oddRight n T⟩ =
        some ⟨4,true::(P (3*(a+1)+1) ++ S),rep [true,true] n ++ T⟩ := by
      cases v <;> rfl
    exact prepend 6 h1 (forward v n (P (3*(a+1)+1) ++ S) T ⟨a+1,S,rfl,hs⟩ ht)
  | @five n S T hs ht =>
    exact popStack v S (rightWord 0 n T) 0 (rightWord 0 n T) hs (Tail.short n ht) rfl
  | @pop g n S T hs ht =>
    obtain ⟨U,m,V,hR,he,hV⟩ := splitMod g n T ht
    rw [hR]
    exact popStack v S U m V hs hV he
  | @initial n T ht =>
    have h1 : run0 (table v) 11 ⟨0,[],initRight n T⟩ =
        some ⟨0,[],[false,false,false,true,true,false,false,false,false] ++ E n ++ T⟩ := by cases v <;> rfl
    have h2 : run0 (table v) (special v)
        ⟨0,[],[false,false,false,true,true,false,false,false,false] ++ E n ++ T⟩ =
        some ⟨0,P 3,[false,true,true,false,false,false] ++ E n ++ T⟩ := by cases v <;> rfl
    have h3 : run0 (table v) (last v+3)
        ⟨0,P 3,[false,true,true,false,false,false] ++ E n ++ T⟩ =
        some ⟨0,P 2 ++ P 5,rightWord 0 n T⟩ := by cases v <;> rfl
    exact ⟨11+special v+(last v+3),⟨0,P 2 ++ P 5,rightWord 0 n T⟩,by omega,
      Good.transfer 0 n Stack.bottom ht,join0 (join0 h1 h2) h3⟩

def entry : Z0 := ⟨0,P 2 ++ P 5,[]⟩
theorem seed (v : Variant) : run0 (table v) (seedCost v) ⟨0,[],[]⟩ = some entry := by cases v <;> rfl
theorem seedGood : Good entry := Good.empty Stack.bottom

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ (t : Nat) (z : Z0), n ≤ t ∧ Good z ∧ run0 (table v) t ⟨0,[],[]⟩ = some z := by
  induction n with
  | zero => exact ⟨seedCost v,entry,by omega,seedGood,seed v⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hz,hr⟩ := ih
    obtain ⟨k,z',hk,hz',hr'⟩ := returnA v z hz
    exact ⟨t+k,z',by omega,hz',join0 hr hr'⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,u,ht,hu,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some u :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem ld8 (m : Machine) (hm : compatible (table LD8) m) : NeverHalts m := never LD8 m hm
theorem lf41 (m : Machine) (hm : compatible (table LF41) m) : NeverHalts m := never LF41 m hm
theorem lf42 (m : Machine) (hm : compatible (table LF42) m) : NeverHalts m := never LF42 m hm
#print axioms ld8
#print axioms lf41
#print axioms lf42
end BB6.Agent32Raw30ZeroREPacketGap
