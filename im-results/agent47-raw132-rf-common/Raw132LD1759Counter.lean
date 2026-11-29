import FastFAR
import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent47Raw132LD1759CounterProof
open BB6Coverage BB6Coverage.Agent31Pump

abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5

def table : PartialMachine := BB6Coverage.FAR.fromCodes [7,12,11,11,13,23,17,2,14,19,0,24]

def hubRep (n : Nat) : Z0 := ⟨F,false::rep [true,true] (n+2) ++ [true],[]⟩
def hub (n : Nat) : Z0 := ⟨F,false::List.replicate (2*n+5) true,[]⟩
def enc : List Bool → List Bool
  | [] => [true]
  | b::bs => true::b::enc bs

def pad : Bool → List Bool
  | false => [false,false]
  | true => [true,false]

def counter (bs : List Bool) (extra : Bool) : Z0 :=
  ⟨E,[false,false],enc bs ++ pad extra⟩

theorem enc_true_prefix (r : Nat) (tail : List Bool) :
    enc (List.replicate r true ++ false::tail) =
      true :: rep [true,true] r ++ false :: enc tail := by
  induction r with
  | zero => simp [enc,rep]
  | succ r ih =>
    simp only [List.replicate_succ,enc,rep,List.cons_append,List.append_assoc]
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using
      congrArg (fun xs => true::true::xs) ih

theorem enc_false_prefix (r : Nat) (tail : List Bool) :
    enc (List.replicate r false ++ true::tail) =
      true :: rep [false,true] r ++ true :: enc tail := by
  induction r with
  | zero => simp [enc,rep]
  | succ r ih =>
    simp only [List.replicate_succ,enc,rep,List.cons_append,List.append_assoc]
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using
      congrArg (fun xs => true::false::xs) ih

theorem enc_all_true (r : Nat) : enc (List.replicate r true) = true :: rep [true,true] r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ,enc,rep,List.cons_append]
    simpa only [List.cons_append,List.nil_append] using congrArg (fun xs => true::true::xs) ih

theorem enc_all_false (r : Nat) : enc (List.replicate r false) = true :: rep [false,true] r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ,enc,rep,List.cons_append]
    simpa only [List.cons_append,List.nil_append] using congrArg (fun xs => true::false::xs) ih

theorem enter (R : List Bool) :
    run0 table 2 ⟨E,[false,false],R⟩ = some ⟨E,[true,false],R⟩ := by rfl

theorem eRightOne (L R : List Bool) :
    run0 table 1 ⟨E,true::L,true::R⟩ = some ⟨E,true::true::L,R⟩ := by rfl

theorem eRightZero (L R : List Bool) :
    run0 table 1 ⟨E,true::L,false::R⟩ = some ⟨E,false::true::L,R⟩ := by rfl

theorem ePair (L R : List Bool) :
    run0 table 2 ⟨E,[true,true]++L,[true,true]++R⟩ =
      some ⟨E,[true,true]++[true,true]++L,R⟩ := by rfl

theorem eZero (L R : List Bool) :
    run0 table 1 ⟨E,false::L,R⟩ = some ⟨D,L,true::R⟩ := by rfl

theorem dPair (L R : List Bool) :
    run0 table 2 ⟨D,[true,true]++L,R⟩ = some ⟨D,L,[false,true]++R⟩ := by rfl

theorem dOne (L R : List Bool) :
    run0 table 1 ⟨D,true::L,R⟩ = some ⟨A,L,true::R⟩ := by rfl

theorem aZero (L R : List Bool) :
    run0 table 1 ⟨A,false::L,R⟩ = some ⟨B,R.headD false::true::L,R.tail⟩ := by rfl

theorem cyclePair (L R : List Bool) :
    run0 table 4 ⟨B,[true,true]++L,[false,true]++R⟩ =
      some ⟨B,[true,true]++[true,true]++L,R⟩ := by rfl

theorem bcFinish (L : List Bool) :
    run0 table 2 ⟨B,true::L,[true]⟩ = some ⟨F,false::true::true::L,[]⟩ := by rfl

theorem dZero (R : List Bool) :
    run0 table 1 ⟨D,[false],false::R⟩ = some ⟨E,[false,false],R⟩ := by rfl

theorem fZero (L R : List Bool) :
    run0 table 1 ⟨F,false::L,R⟩ = some ⟨A,L,false::R⟩ := by rfl

theorem aPair (L R : List Bool) :
    run0 table 2 ⟨A,[true,true]++L,R⟩ = some ⟨A,L,[true,false]++R⟩ := by rfl

theorem aOne (R : List Bool) :
    run0 table 1 ⟨A,[true],R⟩ = some ⟨D,[],false::R⟩ := by rfl

theorem dZeroBlank (R : List Bool) :
    run0 table 1 ⟨D,[],false::R⟩ = some ⟨E,[false,false],R⟩ := by rfl

theorem repRotateEntry (n : Nat) :
    rep [true,false] (n+2) ++ [false] =
      true :: rep [false,true] (n+1) ++ [false,false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true,false] ++ (rep [true,false] (n+2) ++ [false]) =
      [true,false] ++ (true :: rep [false,true] (n+1) ++ [false,false])
    rw [ih]

theorem entry (n : Nat) :
    run0 table (2*n+7) (hubRep n) =
      some (counter (List.replicate (n+1) false) false) := by
  have h0 : run0 table 1 (hubRep n) =
      some ⟨A,rep [true,true] (n+2) ++ [true],[false]⟩ := by
    simpa [hubRep] using fZero (rep [true,true] (n+2) ++ [true]) []
  have hs : run0 table (2*(n+2))
      ⟨A,rep [true,true] (n+2) ++ [true],[false]⟩ =
      some ⟨A,[true],rep [true,false] (n+2) ++ [false]⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepL table A [] [] [true,true] [true,false] 2 aPair (n+2) [true] [false]
  have h1 : run0 table 1 ⟨A,[true],rep [true,false] (n+2) ++ [false]⟩ =
      some ⟨D,[],false::rep [true,false] (n+2) ++ [false]⟩ := by
    exact aOne _
  have h2 : run0 table 1 ⟨D,[],false::rep [true,false] (n+2) ++ [false]⟩ =
      some ⟨E,[false,false],rep [true,false] (n+2) ++ [false]⟩ := by
    exact dZeroBlank _
  have H := join0 (join0 (join0 h0 hs) h1) h2
  have henc : enc (List.replicate (n+1) false) ++ pad false =
      rep [true,false] (n+2) ++ [false] := by
    rw [enc_all_false]
    simp [pad,repRotateEntry,List.append_assoc]
  rw [show 1+2*(n+2)+1+1=2*n+7 by omega] at H
  simpa only [counter,henc] using H

theorem bridge (k : Nat) :
    run0 table (4*k+8) (counter (List.replicate k true) false) =
      some (counter (List.replicate k false) true) := by
  rw [counter,enc_all_true]
  have h0 : run0 table 2 ⟨E,[false,false],true::rep [true,true] k ++ [false,false]⟩ =
      some ⟨E,[true,false],true::rep [true,true] k ++ [false,false]⟩ := enter _
  have h1 : run0 table 1 ⟨E,[true,false],true::rep [true,true] k ++ [false,false]⟩ =
      some ⟨E,[true,true,false],rep [true,true] k ++ [false,false]⟩ := by
    simpa only [List.cons_append,List.append_assoc] using eRightOne [false] (rep [true,true] k ++ [false,false])
  have hs : run0 table (2*k) ⟨E,[true,true,false],rep [true,true] k ++ [false,false]⟩ =
      some ⟨E,[true,true]++rep [true,true] k ++ [false],[false,false]⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepR table E [true,true] [] [true,true] [true,true] 2 ePair k [false] [false,false]
  have hlast : run0 table 1 ⟨E,[true,true]++rep [true,true] k ++ [false],[false,false]⟩ =
      some ⟨E,false::rep [true,true] (k+1) ++ [false],[false]⟩ := by
    have h := eRightZero ([true]++rep [true,true] k ++ [false]) [false]
    have hr : rep [true,true] (k+1) = [true,true]++rep [true,true] k := by
      rw [show k+1=Nat.succ k by omega]; rfl
    simpa [hr,List.append_assoc] using h
  have hz : run0 table 1 ⟨E,false::rep [true,true] (k+1) ++ [false],[false]⟩ =
      some ⟨D,rep [true,true] (k+1) ++ [false],[true,false]⟩ := eZero _ _
  have hback : run0 table (2*(k+1))
      ⟨D,rep [true,true] (k+1) ++ [false],[true,false]⟩ =
      some ⟨D,[false],rep [false,true] (k+1) ++ [true,false]⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepL table D [] [] [true,true] [false,true] 2 dPair (k+1) [false] [true,false]
  have hend : run0 table 1
      ⟨D,[false],false::true::rep [false,true] k ++ [true,false]⟩ =
      some ⟨E,[false,false],true::rep [false,true] k ++ [true,false]⟩ := rfl
  have hr : rep [false,true] (k+1) = [false,true]++rep [false,true] k := by
    rw [show k+1=Nat.succ k by omega]; rfl
  have hback' : run0 table (2*(k+1))
      ⟨D,rep [true,true] (k+1) ++ [false],[true,false]⟩ =
      some ⟨D,[false],false::true::rep [false,true] k ++ [true,false]⟩ := by
    simpa [hr,List.append_assoc] using hback
  have H := join0 (join0 (join0 (join0 h0 h1) (join0 hs hlast)) hz) (join0 hback' hend)
  rw [show 2+1+(2*k+1)+1+(2*(k+1)+1)=4*k+8 by omega] at H
  simpa [counter,pad,enc_all_false,List.append_assoc] using H

theorem repTruePairs (n : Nat) : rep [true,true] n = List.replicate (2*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep [true,true] (n+1) = [true,true] ++ rep [true,true] n := by rfl
      _ = [true,true] ++ List.replicate (2*n) true := by rw [ih]
      _ = List.replicate (2*(n+1)) true := by
        have h : 2*(n+1) = (2*n)+1+1 := by omega
        rw [h,List.replicate_succ,List.replicate_succ]
        rfl

theorem repOne (n : Nat) : rep [true] n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep [true] (n+1) = [true] ++ rep [true] n := by rfl
      _ = true :: List.replicate n true := by rw [ih]; rfl
      _ = List.replicate (n+1) true := by rw [List.replicate_succ]

theorem replicateOneCommute (n : Nat) :
    true :: List.replicate n true = List.replicate n true ++ [true] := by
  rw [← repOne n]
  exact (rep_snoc [true] n).symm

theorem hubRep_eq (n : Nat) : hubRep n = hub n := by
  have h : rep [true,true] (n+2) ++ [true] = List.replicate (2*n+5) true := by
    rw [repTruePairs]
    have ht : 2*n+5 = 2*(n+2)+1 := by omega
    rw [ht,List.replicate_succ]
    exact (replicateOneCommute (2*(n+2))).symm
  simp [hubRep,hub,h]

theorem finishScanLeft (k : Nat) :
    false::true::true::true::rep [true,true] k ++ [false] =
      false::List.replicate (2*k+3) true ++ [false] := by
  rw [repTruePairs]
  have h : 2*k+3 = (2*k)+1+1+1 := by omega
  rw [h,List.replicate_succ,List.replicate_succ,List.replicate_succ]

theorem finish (k : Nat) :
    run0 table (8*k+16) (counter (List.replicate k true) true) = some (hubRep k) := by
  rw [counter,enc_all_true]
  have h0 : run0 table 2 ⟨E,[false,false],true::rep [true,true] k ++ [true,false]⟩ =
      some ⟨E,[true,false],true::rep [true,true] k ++ [true,false]⟩ := enter _
  have h1 : run0 table 1 ⟨E,[true,false],true::rep [true,true] k ++ [true,false]⟩ =
      some ⟨E,[true,true,false],rep [true,true] k ++ [true,false]⟩ := by
    simpa only [List.cons_append,List.append_assoc] using eRightOne [false] (rep [true,true] k ++ [true,false])
  have hs : run0 table (2*k) ⟨E,[true,true,false],rep [true,true] k ++ [true,false]⟩ =
      some ⟨E,[true,true]++rep [true,true] k ++ [false],[true,false]⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepR table E [true,true] [] [true,true] [true,true] 2 ePair k [false] [true,false]
  have hm : run0 table 1 ⟨E,[true,true]++rep [true,true] k ++ [false],[true,false]⟩ =
      some ⟨E,[true,true,true]++rep [true,true] k ++ [false],[false]⟩ := by
    simpa only [List.cons_append,List.append_assoc] using eRightOne ([true]++rep [true,true] k ++ [false]) [false]
  have hb : run0 table 1 ⟨E,[true,true,true]++rep [true,true] k ++ [false],[false]⟩ =
      some ⟨E,false::true::true::true::rep [true,true] k ++ [false],[]⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using eRightZero ([true,true]++rep [true,true] k ++ [false]) []
  have hscan := join0 (join0 (join0 h0 h1) (join0 hs hm)) hb
  have hscan' : run0 table (2+1+(2*k+1)+1)
      ⟨E,[false,false],true::rep [true,true] k ++ [true,false]⟩ =
      some ⟨E,false::List.replicate (2*k+3) true ++ [false],[]⟩ := by
    have htime : 2+1+(2*k+1)+1 = 2*k+5 := by omega
    simpa only [htime,finishScanLeft] using hscan
  have hz : run0 table 1
      ⟨E,false::List.replicate (2*k+3) true ++ [false],[]⟩ =
      some ⟨D,List.replicate (2*k+3) true ++ [false],[true]⟩ := eZero _ _
  have hback : run0 table (2*(k+1))
      ⟨D,List.replicate (2*k+3) true ++ [false],[true]⟩ =
      some ⟨D,[true,false],rep [false,true] (k+1) ++ [true]⟩ := by
    have hL : List.replicate (2*k+3) true ++ [false] = rep [true,true] (k+1) ++ [true,false] := by
      rw [repTruePairs]
      have h : 2*k+3 = 2*(k+1)+1 := by omega
      rw [h,List.replicate_succ]
      rw [replicateOneCommute (2*(k+1))]
      simp [List.append_assoc]
    rw [hL]
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepL table D [] [] [true,true] [false,true] 2 dPair (k+1) [true,false] [true]
  have hd : run0 table 1 ⟨D,[true,false],rep [false,true] (k+1) ++ [true]⟩ =
      some ⟨A,[false],true::rep [false,true] (k+1) ++ [true]⟩ := dOne [false] _
  have ha : run0 table 1 ⟨A,[false],true::rep [false,true] (k+1) ++ [true]⟩ =
      some ⟨B,[true,true],rep [false,true] (k+1) ++ [true]⟩ := by
    simpa only [List.headD_cons,List.tail_cons,List.cons_append,List.append_assoc] using aZero [] (true :: rep [false,true] (k+1) ++ [true])
  have hc : run0 table (4*(k+1))
      ⟨B,[true,true],rep [false,true] (k+1) ++ [true]⟩ =
      some ⟨B,rep [true,true] (k+2),[true]⟩ := by
    simpa [rep,List.append_assoc] using
      sweepR table B [true,true] [] [false,true] [true,true] 4 cyclePair (k+1) [] [true]
  have hf : run0 table 2 ⟨B,true::(rep [true,true] (k+2)).tail,[true]⟩ =
      some ⟨F,false::true::true::(rep [true,true] (k+2)).tail,[]⟩ := bcFinish _
  have hfinish : run0 table 2 ⟨B,true::(rep [true,true] (k+2)).tail,[true]⟩ =
      some (hubRep k) := by
    have hP : rep [true,true] (k+2) = [true,true] ++ rep [true,true] (k+1) := by
      rw [show k+2=Nat.succ (k+1) by omega]; rfl
    have htail : (rep [true,true] (k+2)).tail = true :: rep [true,true] (k+1) := by
      rw [hP]
      rfl
    have hhub : false::true::true::(rep [true,true] (k+2)).tail =
        false::rep [true,true] (k+2) ++ [true] := by
      rw [htail,hP,repTruePairs]
      exact congrArg (fun xs => false::true::true::xs) (replicateOneCommute (2*(k+1)))
    simpa [hubRep,hhub] using hf
  have H := join0 (join0 (join0 (join0 (join0 (join0 hscan' hz) hback) hd) ha) hc) hfinish
  rw [show 2+1+(2*k+1)+1+1+2*(k+1)+1+1+4*(k+1)+2=8*k+16 by omega] at H
  simpa [pad] using H

theorem increment (r : Nat) (tail : List Bool) (extra : Bool) :
    run0 table (4*r+8) (counter (List.replicate r true ++ false::tail) extra) =
      some (counter (List.replicate r false ++ true::tail) extra) := by
  rw [counter,enc_true_prefix]
  have h0 : run0 table 2
      ⟨E,[false,false],true :: rep [true,true] r ++ false :: enc tail ++ pad extra⟩ =
      some ⟨E,[true,false],true :: rep [true,true] r ++ false :: enc tail ++ pad extra⟩ := enter _
  have h1 : run0 table 1
      ⟨E,[true,false],true :: rep [true,true] r ++ false :: enc tail ++ pad extra⟩ =
      some ⟨E,[true,true,false],rep [true,true] r ++ false :: enc tail ++ pad extra⟩ := by
    simpa only [List.cons_append,List.append_assoc] using
      eRightOne [false] (rep [true,true] r ++ false :: enc tail ++ pad extra)
  have hs : run0 table (2*r)
      ⟨E,[true,true,false],rep [true,true] r ++ false :: enc tail ++ pad extra⟩ =
      some ⟨E,[true,true] ++ rep [true,true] r ++ [false],false :: enc tail ++ pad extra⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepR table E [true,true] [] [true,true] [true,true] 2 ePair r [false]
        (false :: enc tail ++ pad extra)
  have hlast : run0 table 1
      ⟨E,[true,true] ++ rep [true,true] r ++ [false],false :: enc tail ++ pad extra⟩ =
      some ⟨E,false :: rep [true,true] (r+1) ++ [false],enc tail ++ pad extra⟩ := by
    have h := eRightZero ([true] ++ rep [true,true] r ++ [false]) (enc tail ++ pad extra)
    have hr : rep [true,true] (r+1) = [true,true] ++ rep [true,true] r := by
      rw [show r+1 = Nat.succ r by omega]
      rfl
    simpa [hr,List.append_assoc] using h
  have hscan := join0 (join0 h0 h1) (join0 hs hlast)
  have hz : run0 table 1
      ⟨E,false :: rep [true,true] (r+1) ++ [false],enc tail ++ pad extra⟩ =
      some ⟨D,rep [true,true] (r+1) ++ [false],true :: enc tail ++ pad extra⟩ := eZero _ _
  have hback : run0 table (2*(r+1))
      ⟨D,rep [true,true] (r+1) ++ [false],true :: enc tail ++ pad extra⟩ =
      some ⟨D,[false],rep [false,true] (r+1) ++ true :: enc tail ++ pad extra⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using
      sweepL table D [] [] [true,true] [false,true] 2 dPair (r+1) [false]
        (true :: enc tail ++ pad extra)
  have hend : run0 table 1
      ⟨D,[false],false :: true :: rep [false,true] r ++ true :: enc tail ++ pad extra⟩ =
      some ⟨E,[false,false],true :: rep [false,true] r ++ true :: enc tail ++ pad extra⟩ := by rfl
  have hback' : run0 table (2*(r+1))
      ⟨D,rep [true,true] (r+1) ++ [false],true :: enc tail ++ pad extra⟩ =
      some ⟨D,[false],false :: true :: rep [false,true] r ++ true :: enc tail ++ pad extra⟩ := by
    have hr : rep [false,true] (r+1) = [false,true] ++ rep [false,true] r := by
      rw [show r+1 = Nat.succ r by omega]
      rfl
    simpa [hr,List.append_assoc] using hback
  have H := join0 (join0 (join0 hscan hz) hback') hend
  have henc : true :: rep [false,true] r ++ true :: enc tail =
      enc (List.replicate r false ++ true::tail) := by
    rw [enc_false_prefix]
  rw [show 2+1+(2*r+1)+1+2*(r+1)+1 = 4*r+8 by omega] at H
  simpa only [counter,pad,List.append_assoc,henc] using H

def incBits : List Bool → Option (List Bool)
  | [] => none
  | false::bs => some (true::bs)
  | true::bs => (incBits bs).map (fun tail => false::tail)

def leadingOnes : List Bool → Nat
  | [] => 0
  | false::_ => 0
  | true::bs => leadingOnes bs + 1

theorem inc_shape (bs bs' : List Bool) (h : incBits bs = some bs') :
    ∃ r tail, bs = List.replicate r true ++ false::tail ∧
      bs' = List.replicate r false ++ true::tail ∧ leadingOnes bs = r := by
  induction bs generalizing bs' with
  | nil => simp [incBits] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp [incBits,leadingOnes] at h
      subst bs'
      exact ⟨0,bs,by simp,by simp,by simp [leadingOnes]⟩
    | true =>
      have hmap : (incBits bs).map (fun t => false::t) = some bs' := by
        simpa [incBits] using h
      cases hi : incBits bs with
      | none => simp [hi] at hmap
      | some mid =>
        simp [hi] at hmap
        subst bs'
        obtain ⟨r,tail,hbs,hmid,hlead⟩ := ih mid hi
        refine ⟨r+1,tail,?_,?_,?_⟩
        · simp [List.replicate_succ,hbs,List.append_assoc]
        · simp [List.replicate_succ,hmid,List.append_assoc]
        · simp [leadingOnes,hlead]

theorem inc_none_eq (bs : List Bool) (h : incBits bs = none) :
    bs = List.replicate bs.length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [incBits] at h
    | true =>
      have h' : incBits bs = none := by simpa [incBits] using h
      have hb := ih h'
      rw [hb]
      simp only [List.length_cons,List.length_replicate]
      rw [List.replicate_succ]

theorem inc_length {bs bs' : List Bool} (h : incBits bs = some bs') :
    bs'.length = bs.length := by
  obtain ⟨r,tail,hbs,hbs',_⟩ := inc_shape bs bs' h
  rw [hbs,hbs']
  simp

inductive Section where
  | hub : Nat → Section
  | pass : Nat → Bool → List Bool → Section

def wellFormed : Section → Prop
  | .hub _ => True
  | .pass n _ bits => bits.length = n+1

def sectionCfg : Section → Z0
  | .hub n => hub n
  | .pass _ extra bits => counter bits extra

def next : Section → Section
  | .hub n => .pass n false (List.replicate (n+1) false)
  | .pass n extra bits =>
      match incBits bits with
      | some bits' => .pass n extra bits'
      | none =>
          if extra then .hub (n+1)
          else .pass n true (List.replicate (n+1) false)

def sectionCost : Section → Nat
  | .hub n => 2*n+7
  | .pass n extra bits =>
      match incBits bits with
      | some _ => 8+4*leadingOnes bits
      | none => if extra then 8*n+24 else 4*n+12

theorem advance (s : Section) (hw : wellFormed s) :
    run0 table (sectionCost s) (sectionCfg s) = some (sectionCfg (next s)) := by
  cases s with
  | hub n =>
    have h := entry n
    rw [hubRep_eq] at h
    simpa [sectionCost,sectionCfg,next] using h
  | pass n extra bits =>
    change bits.length = n+1 at hw
    cases hi : incBits bits with
    | some bits' =>
      obtain ⟨r,tail,hbits,hnext,hlead⟩ := inc_shape bits bits' hi
      subst bits
      simp [sectionCost,sectionCfg,next,hi,hlead]
      rw [show 8+4*r=4*r+8 by omega]
      simpa [hnext] using increment r tail extra
    | none =>
      have hbits : bits = List.replicate (n+1) true := by
        calc
          bits = List.replicate bits.length true := inc_none_eq bits hi
          _ = List.replicate (n+1) true := by rw [hw]
      subst bits
      cases extra with
      | false =>
        simp [sectionCost,sectionCfg,next,hi]
        rw [show 4*n+12=4*(n+1)+8 by omega]
        exact bridge (n+1)
      | true =>
        simp [sectionCost,sectionCfg,next,hi]
        rw [show 8*n+24=8*(n+1)+16 by omega]
        have h := finish (n+1)
        rw [hubRep_eq] at h
        exact h

theorem next_wf (s : Section) (h : wellFormed s) : wellFormed (next s) := by
  cases s with
  | hub n => simp [wellFormed,next]
  | pass n extra bits =>
    cases hi : incBits bits with
    | some bits' =>
      have hl := inc_length hi
      simpa [wellFormed,next,hi] using hl.trans h
    | none =>
      cases extra <;> simp [wellFormed,next,hi]

def orbit : Nat → Section
  | 0 => .hub 1
  | n+1 => next (orbit n)

def family (n : Nat) : Z0 := sectionCfg (orbit n)
def orbitCost (n : Nat) : Nat := sectionCost (orbit n)

theorem orbit_wf (n : Nat) : wellFormed (orbit n) := by
  induction n with
  | zero => simp [orbit,wellFormed]
  | succ n ih => exact next_wf (orbit n) ih

theorem positive (n : Nat) : 0 < orbitCost n := by
  unfold orbitCost
  cases h : orbit n with
  | hub k => simp [sectionCost]
  | pass k extra bits =>
    cases hi : incBits bits <;> cases extra <;> simp [sectionCost,hi] <;> omega

theorem growth (n : Nat) :
    run0 table (orbitCost n) (family n) = some (family (n+1)) := by
  simpa [orbitCost,family,orbit] using advance (orbit n) (orbit_wf n)

def blank : Z0 := ⟨A,[],[]⟩
theorem blank_to_hub1 : run0 table 41 blank = some (hub 1) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact never_of_growth table family 41 orbitCost blank_to_hub1 positive growth m hm

end BB6.Agent47Raw132LD1759CounterProof

#print axioms BB6.Agent47Raw132LD1759CounterProof.never
