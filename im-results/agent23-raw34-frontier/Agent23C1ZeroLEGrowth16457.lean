import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Growth16457

def p : PartialMachine := table [21,9,22,0,11,6,16,23,21,19,20,7]
abbrev ones (n : Nat) := rep [true] n
abbrev zeros (n : Nat) := rep [false] n
-- Code false represents a single zero, true represents 01. Terminal zero is explicit.
def enc : List Bool → List Bool
  | [] => [false]
  | false::r => false::enc r
  | true::r => false::true::enc r

theorem enc_z (r : List Bool) : ∃ R, enc r = false::R := by
  cases r with
  | nil => exact ⟨[],rfl⟩
  | cons b r => cases b <;> exact ⟨_,rfl⟩

theorem enc_prefix (n : Nat) (r : List Bool) : enc (zeros n ++ r) = zeros n ++ enc r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.cons_append,List.nil_append,enc,ih]

def suffix : List Nat → List Bool
  | [] => []
  | k::xs => false::(ones (k+3) ++ suffix xs)
def stack (n : Nat) (xs : List Nat) : List Bool := ones (n+4) ++ suffix xs
inductive Kind where
  | g
  | b (n : Nat) (xs : List Nat)
  | c (n : Nat) (xs : List Nat)
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def conf : Kind → List Bool → Z0
  | .g,r => A [false,true] (enc r)
  | .b n xs,r => A (stack n xs) (enc r)
  | .c n xs,r => A (false::stack n xs) (enc r)
def popKind : List Nat → Kind
  | [] => .g
  | n::xs => .c n xs

inductive RC where
  | pair (r : List Bool)
  | two (r : List Bool)
  | three (r : List Bool)
  | many (r : List Bool)
  | small0
  | small1
  | small2

def code : RC → List Bool
  | .pair r => true::r
  | .two r => false::true::r
  | .three r => false::false::true::r
  | .many r => false::false::false::r
  | .small0 => []
  | .small1 => [false]
  | .small2 => [false,false]

theorem allCodes (r : List Bool) : ∃ c, code c = r := by
  cases r with
  | nil => exact ⟨.small0,rfl⟩
  | cons b r =>
    cases b with
    | true => exact ⟨.pair r,rfl⟩
    | false =>
      cases r with
      | nil => exact ⟨.small1,rfl⟩
      | cons b r =>
        cases b with
        | true => exact ⟨.two r,rfl⟩
        | false =>
          cases r with
          | nil => exact ⟨.small2,rfl⟩
          | cons b r =>
            cases b with
            | true => exact ⟨.three r,rfl⟩
            | false => exact ⟨.many r,rfl⟩

def gn : RC → Kind × List Bool
  | .pair r => (.g,true::false::r)
  | .two r => (.g,false::false::true::r)
  | .three r => (.b 2 [],r)
  | .many r => (.g,false::false::true::r)
  | _ => (.g,[false,false,true])
def gc : RC → Nat
  | .pair _ => 7
  | .two _ => 15
  | .three _ => 16
  | _ => 17

theorem stepG (c : RC) : run0 p (gc c) (conf .g (code c)) = some (conf (gn c).1 (gn c).2) := by
  cases c with
  | pair r => obtain ⟨R,hR⟩ := enc_z r; simp only [gc,gn,code,conf,enc,hR]; rfl
  | two r => obtain ⟨R,hR⟩ := enc_z r; simp only [gc,gn,code,conf,enc,hR]; rfl
  | three r => obtain ⟨R,hR⟩ := enc_z r; simp only [gc,gn,code,conf,enc,hR]; rfl
  | many r => obtain ⟨R,hR⟩ := enc_z r; simp only [gc,gn,code,conf,enc,hR]; rfl
  | small0 => rfl
  | small1 => rfl
  | small2 => rfl

def bn (n : Nat) (xs : List Nat) : RC → Kind × List Bool
  | .pair r => (.b (n+1) xs,false::r)
  | .two r => (.c n xs,true::r)
  | .three r => (.b 0 (n::xs),r)
  | .many r => (.c n xs,true::r)
  | _ => (.c n xs,[true])
def bc : RC → Nat
  | .pair _ => 5
  | .two _ => 13
  | .three _ => 16
  | _ => 15

theorem stepB (n : Nat) (xs : List Nat) (c : RC) : run0 p (bc c) (conf (.b n xs) (code c)) = some (conf (bn n xs c).1 (bn n xs c).2) := by
  cases c with
  | pair r => obtain ⟨R,hR⟩ := enc_z r; simp only [bc,bn,code,conf,enc,hR]; rfl
  | two r => obtain ⟨R,hR⟩ := enc_z r; simp only [bc,bn,code,conf,enc,hR]; rfl
  | three r => obtain ⟨R,hR⟩ := enc_z r; simp only [bc,bn,code,conf,enc,hR]; rfl
  | many r => obtain ⟨R,hR⟩ := enc_z r; simp only [bc,bn,code,conf,enc,hR]; rfl
  | small0 => rfl
  | small1 => rfl
  | small2 => rfl

-- The only unbounded transition block is F's left scan over a unary block.
theorem sweepF (n : Nat) (L R : List Bool) : run0 p n ⟨5,ones n++L,R⟩ = some ⟨5,L,zeros n++R⟩ := by
  simpa only [List.nil_append,Nat.one_mul] using sweepL p 5 [] [] [true] [false] 1 (by intro L R; rfl) n L R

theorem drainF (n : Nat) (xs : List Nat) (r : List Bool) :
    run0 p (n+6) ⟨5,ones (n+5)++suffix xs,true::enc r⟩ = some (conf (popKind xs) (zeros (n+3) ++ true::r)) := by
  have h1 := sweepF (n+5) (suffix xs) (true::enc r)
  have h2 : run0 p 1 ⟨5,suffix xs,zeros (n+5)++true::enc r⟩ = some (conf (popKind xs) (zeros (n+3) ++ true::r)) := by
    cases xs with
    | nil =>
      simp only [popKind,conf,enc_prefix,enc]
      rw [show zeros (n+3) ++ false::true::enc r = zeros (n+4) ++ true::enc r by rw [show false::true::enc r = [false]++true::enc r by rfl,← List.append_assoc,rep_snoc]; rfl]
      rfl
    | cons k xs =>
      simp only [popKind,conf,enc_prefix,enc]
      rw [show zeros (n+3) ++ false::true::enc r = zeros (n+4) ++ true::enc r by rw [show false::true::enc r = [false]++true::enc r by rfl,← List.append_assoc,rep_snoc]; rfl]
      rfl
  have H := join0 h1 h2
  simpa only [show n+5+1=n+6 by omega] using H

def cn (n : Nat) (xs : List Nat) : RC → Kind × List Bool
  | .pair r => (popKind xs,zeros (n+3) ++ true::false::r)
  | .two r => (popKind xs,zeros (n+5) ++ true::r)
  | .three r => (.b (n+5) xs,r)
  | .many r => (popKind xs,zeros (n+5) ++ true::r)
  | _ => (popKind xs,zeros (n+5) ++ [true])
def cc (n : Nat) : RC → Nat
  | .pair _ => 4+(n+6)
  | .two _ => 10+(n+2+6)
  | .three _ => 16
  | _ => 12+(n+2+6)

theorem stepC (n : Nat) (xs : List Nat) (c : RC) : run0 p (cc n c) (conf (.c n xs) (code c)) = some (conf (cn n xs c).1 (cn n xs c).2) := by
  cases c with
  | pair r =>
    have h1 : run0 p 4 (conf (.c n xs) (code (.pair r))) = some ⟨5,ones (n+5)++suffix xs,true::enc (false::r)⟩ := by rfl
    exact join0 h1 (drainF n xs (false::r))
  | two r =>
    have h1 : run0 p 10 (conf (.c n xs) (code (.two r))) = some ⟨5,ones (n+7)++suffix xs,true::enc r⟩ := by obtain ⟨R,hR⟩ := enc_z r; simp only [conf,code,enc,hR]; rfl
    exact join0 h1 (drainF (n+2) xs r)
  | three r => obtain ⟨R,hR⟩ := enc_z r; simp only [cc,cn,code,conf,enc,hR]; rfl
  | many r =>
    have h1 : run0 p 12 (conf (.c n xs) (code (.many r))) = some ⟨5,ones (n+7)++suffix xs,true::enc r⟩ := by obtain ⟨R,hR⟩ := enc_z r; simp only [conf,code,enc,hR]; rfl
    exact join0 h1 (drainF (n+2) xs r)
  | small0 =>
    have h1 : run0 p 12 (conf (.c n xs) (code .small0)) = some ⟨5,ones (n+7)++suffix xs,[true,false]⟩ := by rfl
    exact join0 h1 (drainF (n+2) xs [])
  | small1 =>
    have h1 : run0 p 12 (conf (.c n xs) (code .small1)) = some ⟨5,ones (n+7)++suffix xs,[true,false]⟩ := by rfl
    exact join0 h1 (drainF (n+2) xs [])
  | small2 =>
    have h1 : run0 p 12 (conf (.c n xs) (code .small2)) = some ⟨5,ones (n+7)++suffix xs,[true,false]⟩ := by rfl
    exact join0 h1 (drainF (n+2) xs [])

theorem live (k : Kind) (r : List Bool) : ∃ t k' r', 0 < t ∧ run0 p t (conf k r) = some (conf k' r') := by
  obtain ⟨c,hc⟩ := allCodes r
  rw [← hc]
  cases k with
  | g => exact ⟨gc c,(gn c).1,(gn c).2,by cases c <;> simp [gc],stepG c⟩
  | b n xs => exact ⟨bc c,(bn n xs c).1,(bn n xs c).2,by cases c <;> simp [bc],stepB n xs c⟩
  | c n xs => exact ⟨cc n c,(cn n xs c).1,(cn n xs c).2,by cases c <;> simp [cc] <;> omega,stepC n xs c⟩

theorem first : run0 p 16 ⟨0,[],[]⟩ = some (conf .g [false,true]) := by rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t kind r, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some (conf kind r) := by
    intro k
    induction k with
    | zero => exact ⟨16,.g,[false,true],by decide,first⟩
    | succ k ih =>
      obtain ⟨t,kind,r,ht,hr⟩ := ih
      obtain ⟨d,kind',r',hp,hd⟩ := live kind r
      exact ⟨t+d,kind',r',by omega,join0 hr hd⟩
  intro n
  obtain ⟨t,kind,r,ht,hr⟩ := arbitrary n
  have hz : (zrun p t start).map project = some (conf kind r) := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms live
#print axioms never
end BB6.Agent23C1ZeroLE.Growth16457
