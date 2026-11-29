import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55RC.M1652
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

abbrev P (k : Nat) := rep [true,true] k

theorem pair_succ (k : Nat) : P (k+1) = true::true::P k := rfl

theorem pair_snoc (k : Nat) : P k ++ [true,true] = true::true::P k := by
  exact rep_snoc [true,true] k

theorem pair_commute (k : Nat) : true::P k = P k ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pair_succ, List.cons_append]
    exact congrArg (fun x => true::true::x) ih

theorem pair_reverse (k : Nat) : (P k).reverse = P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pair_succ, List.reverse_cons, List.reverse_cons, ih, List.append_assoc]
    exact pair_snoc k

theorem scan (k : Nat) (L R : List Bool) :
    run0 table (2*k) ⟨4,true::L,P k ++ R⟩ =
      some ⟨4,true::P k ++ L,R⟩ := by
  exact sweepR table 4 [true] [] [true,true] [true,true] 2 (by intro L R; rfl) k L R

theorem carry (k : Nat) (L R : List Bool) :
    run0 table (2*k+5) ⟨4,true::L,P k ++ false::false::R⟩ =
      some ⟨4,true::false::P k ++ L,true::R⟩ := by
  have h := scan k L (false::false::R)
  have h1 : run0 table 5 ⟨4,true::P k ++ L,false::false::R⟩ =
      some ⟨4,true::false::P k ++ L,true::R⟩ := rfl
  exact join0 h h1

theorem stop (k : Nat) (L R : List Bool) :
    run0 table (2*k+4) ⟨4,true::L,true::P k ++ false::R⟩ =
      some ⟨0,true::P k ++ L,false::false::R⟩ := by
  have h := scan k L (true::false::R)
  have h1 : run0 table 4 ⟨4,true::P k ++ L,true::false::R⟩ =
      some ⟨0,true::P k ++ L,false::false::R⟩ := rfl
  have eq : true::P k ++ false::R = P k ++ true::false::R := by
    change (true::P k) ++ false::R = P k ++ true::false::R
    rw [pair_commute, List.append_assoc]
    rfl
  rw [eq]
  exact join0 h h1

theorem stopEmpty (L : List Bool) :
    run0 table 4 ⟨4,true::L,[true]⟩ = some ⟨0,true::L,[false,false]⟩ := rfl

/-- Finite words of ones separated by isolated zeroes, beginning and ending in 1. -/
inductive Good : List Bool → Prop
  | one : Good [true]
  | more {xs : List Bool} : Good xs → Good (true::xs)
  | sep {xs : List Bool} : Good xs → Good (true::false::xs)

theorem good_pair (k : Nat) : Good (true::P k) := by
  induction k with
  | zero => exact .one
  | succ k ih => rw [pair_succ]; exact .more (.more ih)

theorem good_positive_pair (k : Nat) : Good (P (k+1)) := by
  rw [pair_succ]
  exact .more (good_pair k)

theorem good_join {xs ys : List Bool} (hx : Good xs) (hy : Good ys) :
    Good (xs ++ false::ys) := by
  induction hx with
  | one => exact .sep hy
  | more _ ih => exact .more ih
  | sep _ ih => exact .sep ih

theorem good_reverse_head {xs : List Bool} (h : Good xs) :
    ∃ T, xs.reverse = true::T := by
  induction h with
  | one => exact ⟨[],rfl⟩
  | more _ ih =>
    obtain ⟨T,hT⟩ := ih
    exact ⟨T++[true],by rw [List.reverse_cons,hT];rfl⟩
  | sep _ ih =>
    obtain ⟨T,hT⟩ := ih
    exact ⟨T++[false,true],by rw [List.reverse_cons,List.reverse_cons,hT,List.append_assoc];rfl⟩

theorem back {xs : List Bool} (hx : Good xs) (L R : List Bool) :
    ∃ t, run0 table t ⟨0,xs++L,R⟩ = some ⟨0,L,xs.reverse++R⟩ := by
  induction hx generalizing R with
  | one => exact ⟨1,rfl⟩
  | @more xs hx ih =>
    obtain ⟨t,ht⟩ := ih (true::R)
    have h1 : run0 table 1 ⟨0,(true::xs)++L,R⟩ = some ⟨0,xs++L,true::R⟩ := rfl
    refine ⟨1+t,?_⟩
    rw [List.reverse_cons,List.append_assoc]
    exact join0 h1 ht
  | @sep xs hx ih =>
    obtain ⟨t,ht⟩ := ih (false::true::R)
    have h1 : run0 table 4 ⟨0,(true::false::xs)++L,R⟩ =
      some ⟨0,xs++L,false::true::R⟩ := rfl
    refine ⟨4+t,?_⟩
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact join0 h1 ht

theorem shift (T : List Bool) :
    run0 table 6 ⟨0,[],true::true::true::T⟩ =
      some ⟨4,[true,true,true,true],true::T⟩ := rfl

inductive TailBlock where
  | even (k : Nat) -- 2(k+1) ones, one zero
  | odd (k : Nat)  -- 2k+1 ones, two zeroes
  deriving Repr

def tailCode : List TailBlock → List Bool
  | [] => []
  | .even k :: xs => P (k+1) ++ false::tailCode xs
  | .odd k :: xs => true::P k ++ false::false::tailCode xs

def advanceTail : List TailBlock → List TailBlock
  | [] => [.odd 0]
  | .even k :: xs => .odd (k+1) :: xs
  | .odd k :: xs => .even k :: advanceTail xs

/-- The carry traversal stops in a finite number of run blocks. The left word
    is suitable for the A back-sweep; its reversal plus the right remainder
    is exactly the updated encoding, for arbitrary untouched left tail. -/
theorem tailScan (xs : List TailBlock) (L : List Bool) :
    ∃ t S R, 0 < t ∧ Good S ∧
      run0 table t ⟨4,true::L,true::tailCode xs⟩ = some ⟨0,S++L,R⟩ ∧
      S.reverse ++ R = tailCode (advanceTail xs) := by
  induction xs generalizing L with
  | nil => exact ⟨4,[true],[false,false],by decide,.one,stopEmpty L,rfl⟩
  | cons b xs ih =>
    cases b with
    | even k =>
      refine ⟨2*(k+1)+4,true::P (k+1),false::false::tailCode xs,by omega,
        good_pair _,stop (k+1) L (tailCode xs),?_⟩
      simp only [List.reverse_cons,pair_reverse,List.append_assoc,List.cons_append,List.nil_append,
        advanceTail,tailCode]
      rw [← List.cons_append, pair_commute, List.append_assoc]
      rfl
    | odd k =>
      obtain ⟨t,S,R,ht,hS,hRun,hEnc⟩ := ih (false::P (k+1)++L)
      have h1 := carry (k+1) L (tailCode xs)
      refine ⟨2*(k+1)+5+t,S++false::P (k+1),R,by omega,good_join hS (good_positive_pair k),?_,?_⟩
      · simp only [tailCode,pair_succ,List.cons_append]
        simpa only [pair_succ,List.append_assoc,List.cons_append] using join0 h1 hRun
      · simp only [List.reverse_append,List.reverse_cons,pair_reverse,List.append_assoc,
          List.cons_append,List.nil_append,advanceTail,tailCode]
        rw [hEnc]

inductive HeadBlock where
  | even (k : Nat) -- 2k ones, two zeroes
  | odd (k : Nat)  -- 2k+1 ones, one zero
  deriving Repr

def headCode : HeadBlock → List TailBlock → List Bool
  | .even k, xs => P k ++ false::false::tailCode xs
  | .odd k, xs => true::P k ++ false::tailCode xs

def update : HeadBlock × List TailBlock → HeadBlock × List TailBlock
  | (.even k,xs) => (.odd k,advanceTail xs)
  | (.odd k,xs) => (.even (k+1),xs)

def config (s : HeadBlock × List TailBlock) : Z0 :=
  ⟨4,[true,true,true,true],headCode s.1 s.2⟩

/-- One complete positive-cost macro return for all finite block lists. -/
theorem advance (s : HeadBlock × List TailBlock) :
    ∃ t, 0 < t ∧ run0 table t (config s) = some (config (update s)) := by
  rcases s with ⟨b,xs⟩
  cases b with
  | odd k =>
    have h1 := stop k [true,true,true] (tailCode xs)
    obtain ⟨t,h2⟩ := back (good_pair k) [true,true,true] (false::false::tailCode xs)
    have h3 : run0 table 3 ⟨0,[true,true,true],(true::P k).reverse++false::false::tailCode xs⟩ =
      some ⟨0,[],[true,true,true]++(true::P k).reverse++false::false::tailCode xs⟩ := rfl
    have h4 := shift ((true::P k).reverse++false::false::tailCode xs)
    have H := join0 (join0 (join0 h1 h2) h3) h4
    refine ⟨2*k+4+t+3+6,by omega,?_⟩
    simp only [config,headCode,update]
    have hEq : true::(true::P k).reverse = P (k+1) := by
      rw [List.reverse_cons,pair_reverse,← pair_commute,pair_succ]
    have hEq2 : true::((true::P k).reverse++false::false::tailCode xs) = P (k+1)++false::false::tailCode xs := by
      change (true::(true::P k).reverse)++_ = _
      rw [hEq]
    rw [hEq2] at H
    exact H
  | even k =>
    have h1 := carry k [true,true,true] (tailCode xs)
    obtain ⟨t,S,R,ht,hS,h2,hEnc⟩ := tailScan xs (false::P k++[true,true,true])
    obtain ⟨u,h3⟩ := back hS (false::P k++[true,true,true]) R
    obtain ⟨T,hT⟩ := good_reverse_head hS
    have h4 : run0 table 3 ⟨0,false::P k++[true,true,true],S.reverse++R⟩ =
      some ⟨0,P k++[true,true,true],false::S.reverse++R⟩ := by rw [hT];rfl
    obtain ⟨v,h5⟩ := back (good_pair (k+1)) [] (false::S.reverse++R)
    have hL : P k++[true,true,true] = true::P (k+1) := by
      change P k ++ ([true,true] ++ [true]) = _
      rw [← List.append_assoc, pair_snoc, pair_succ]
      simp only [List.cons_append]
      rw [← pair_commute]
    have hRev : (true::P (k+1)).reverse = [true,true,true]++P k := by
      rw [List.reverse_cons,pair_reverse,pair_succ]
      simp only [List.cons_append,List.nil_append]
      rw [← pair_commute]
    rw [hRev] at h5
    rw [← hL] at h5
    simp only [List.append_nil,List.cons_append,List.nil_append] at h5
    have h6 := shift (P k++false::(S.reverse++R))
    have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
    refine ⟨2*k+5+t+u+3+v+6,by omega,?_⟩
    simp only [config,headCode,update]
    simpa only [List.cons_append,List.append_assoc,hEnc] using H

abbrev seed : HeadBlock × List TailBlock := (.even 0,[.odd 0])

theorem first : run0 table 31 ⟨0,[],[]⟩ = some (config seed) := rfl

def orbit : Nat → HeadBlock × List TailBlock
  | 0 => seed
  | n+1 => update (orbit n)

noncomputable def cost (n : Nat) : Nat := Classical.choose (advance (orbit n))

theorem cost_pos (n : Nat) : 0 < cost n := (Classical.choose_spec (advance (orbit n))).1

theorem growth (n : Nat) : run0 table (cost n) (config (orbit n)) =
    some (config (orbit (n+1))) := (Classical.choose_spec (advance (orbit n))).2

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => config (orbit n)) 31 cost first cost_pos growth m hm

#print axioms growth
#print axioms advance
#print axioms first
#print axioms never
end BB6.Agent9Raw55RC.M1652
