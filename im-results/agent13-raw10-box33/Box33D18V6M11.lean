import Box33SourceBridge

namespace BB6.Agent13.Box33D18V6M11
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .D true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .F false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .C false c)
  | .E,false => some (right .B false c)
  | .E,true => none
  | .F,false => some (right .A true c)
  | .F,true => some (left .F false c)

def run : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step c).bind (run n)

theorem run_add (m n : Nat) (c : Config) :
    run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [run]
    cases h : step c <;> simp [ih]

def atL (q : Q) (l r : Stream) : Config := ⟨q,pop l,l 0,r⟩
def atA (l r : Stream) : Config := ⟨.A,l,false,r⟩
def pad (b a : Bool) (r : Stream) := push b (push a (push a (push a r)))
def enc : List (Bool × Bool) → Stream
  | [] => zeros
  | (b,a)::w => pad b a (enc w)

theorem enc_zeroes (k : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate k (false,false) ++ w) = rep false (4*k) (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 4*(k+1)=4*k+4 by omega]
    rfl

theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,pad,Box33BinaryCounter.zero_push]


def low (b : Bool) (w : List (Bool × Bool)) : Config :=
  atA zeros (if b then push false (push true (enc w)) else rep false 3 (enc w))
def carry (k : Nat) (w : List (Bool × Bool)) : Config :=
  atA (rep true (4*k+1) zeros) (enc w)

theorem start (b : Bool) (w : List (Bool × Bool)) :
    run (if b then 8 else 7) (low b w) = some (carry 0 w) := by
  cases b <;> simp [run,step,low,atA,carry,rep,left,right,Box33BinaryCounter.zero_push]

theorem clearEven (k : Nat) (l r : Stream) :
    run (2*k) (atL .D (rep true (2*k) (push false l)) r) =
    some (⟨.D,l,false,rep false (2*k) r⟩ : Config) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2=2+2*k by omega,run_add]
    have h : run 2 (atL .D (rep true (2+2*k) (push false l)) r) =
        some (atL .D (rep true (2*k) (push false l)) (push false (push false r))) := by
      rw [show 2+2*k=2*k+2 by omega]
      rfl
    rw [h,Option.bind_some,ih]
    rw [show push false (push false r)=rep false 2 r by rfl,←rep_add,Nat.add_comm]

theorem clearOddDirect (k : Nat) (l r : Stream) :
    run (2*k+1) (atL .D (rep true (2*k+1) (push false l)) r) =
    some (⟨.C,l,false,rep false (2*k+1) r⟩ : Config) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,show 2*k+1+2=2+(2*k+1) by omega,run_add]
    have h : run 2 (atL .D (rep true (2+(2*k+1)) (push false l)) r) =
        some (atL .D (rep true (2*k+1) (push false l)) (push false (push false r))) := by
      rw [show 2+(2*k+1)=2*k+1+2 by omega]
      rfl
    rw [h,Option.bind_some,ih]
    rw [show push false (push false r)=rep false 2 r by rfl,←rep_add]
    congr 3 <;> omega

theorem clearAodd (n : Nat) (l r : Stream) :
    run (3+(2*n+1)+1)
      (atA (rep true (2*n+1) (push false l)) (push false r)) =
      some (atL .A l (rep false (2*n+3) (push true r))) := by
  rw [run_add,run_add]
  have h : run 3
      (atA (rep true (2*n+1) (push false l)) (push false r)) =
      some (atL .D (rep true (2*n+1) (push false l)) (push false (push true r))) := by rfl
  rw [h,Option.bind_some,clearOddDirect,Option.bind_some]
  simp [run,step,left,atL]
  change rep false 1 (rep false (2*n+1) (rep false 1 (push true r))) = rep false (2*n+3) (push true r)
  rw [←rep_add,←rep_add]
  rw [show 1+(2*n+1)+1=2*n+3 by omega]

theorem clearAeven (n : Nat) (l r : Stream) :
    run (3+(2*n+2)+4)
      (atA (rep true (2*n+2) (push false l)) (push false r)) =
      some (atA l (push false (push true (rep false (2*n+1) (push true r))))) := by
  rw [run_add,run_add]
  have h : run 3
      (atA (rep true (2*n+2) (push false l)) (push false r)) =
      some (atL .D (rep true (2*n+2) (push false l)) (push false (push true r))) := by rfl
  rw [h,Option.bind_some,show 2*n+2=2*(n+1) by omega,clearEven,Option.bind_some]
  rw [show 2*(n+1)=2*n+2 by omega,show 2*n+2=2*n+1+1 by omega]
  simp [run,step,atA,rep,left,right]
  rw [show push false (push true r)=rep false 1 (push true r) by rfl,←rep_add]
  rfl

theorem carry0 (k : Nat) (a : Bool) (w : List (Bool × Bool)) :
    run (3+(4*k+1)+1) (carry k ((false,a)::w)) =
    some (low false (List.replicate k (false,false) ++ (true,a)::w)) := by
  unfold carry
  simp only [enc,pad]
  have h := clearAodd (2*k) zeros (push a (push a (push a (enc w))))
  simp only [Box33BinaryCounter.zero_push] at h
  rw [show 2*(2*k)+1=4*k+1 by omega,show 2*(2*k)+3=3+4*k by omega] at h
  rw [h,low,enc_zeroes,rep_add]
  rfl

theorem carry11 (k : Nat) (w : List (Bool × Bool)) :
    run 8 (carry k ((true,true)::w)) = some (carry (k+1) w) := by
  unfold carry
  rw [show 4*(k+1)+1=(4*k+1)+4 by omega]
  rfl

theorem carry10 (k : Nat) (w : List (Bool × Bool)) :
    run (13+(3+(4*k+2)+4)) (carry k ((true,false)::w)) =
    some (low true (List.replicate k (false,false) ++ (false,true)::w)) := by
  rw [run_add]
  have h : run 13 (carry k ((true,false)::w)) =
      some (atA (rep true (4*k+2) zeros) (push false (push true (push true (enc w))))) := by rfl
  rw [h,Option.bind_some]
  have h3 := clearAeven (2*k) zeros (push true (push true (enc w)))
  simp only [Box33BinaryCounter.zero_push] at h3
  rw [show 2*(2*k)+2=4*k+2 by omega,show 2*(2*k)+1=4*k+1 by omega] at h3
  rw [h3,low,enc_zeroes,rep_add]
  rfl

inductive Safe : Config → Prop where
  | lo (b : Bool) (w : List (Bool × Bool)) : Safe (low b w)
  | ca (k : Nat) (w : List (Bool × Bool)) : Safe (carry k w)

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run k c=some c' ∧ Safe c' := by
  cases hc with
  | lo b w => exact ⟨_,_,by cases b <;> decide,start b w,Safe.ca ..⟩
  | ca k w =>
    cases w with
    | nil =>
      have h : carry k [] = carry k [(false,false)] := by unfold carry; rw [enc_nil]
      rw [h]
      exact ⟨3+(4*k+1)+1,_,by omega,carry0 k false [],Safe.lo ..⟩
    | cons ab w =>
      rcases ab with ⟨b,a⟩
      cases b
      · exact ⟨3+(4*k+1)+1,_,by omega,carry0 k a w,Safe.lo ..⟩
      · cases a
        · exact ⟨13+(3+(4*k+2)+4),_,by omega,carry10 k w,Safe.lo ..⟩
        · exact ⟨8,_,by omega,carry11 k w,Safe.ca ..⟩

theorem never_safe (n : Nat) (c : Config) (hc : Safe c) : run n c ≠ none := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    intro h
    obtain ⟨k,c',hk,hr,hc'⟩ := safeProgress c hc
    by_cases hnk : n ≤ k
    · have he : n+(k-n)=k := by omega
      rw [←he,run_add,h] at hr
      contradiction
    · have he : k+(n-k)=n := by omega
      rw [←he,run_add,hr,Option.bind_some] at h
      exact ih (n-k) (by omega) c' hc' h

def blank : Config := ⟨.A,zeros,false,zeros⟩
theorem never_blank (n : Nat) : run n blank ≠ none := by
  have h : blank = low false [] := by
    simp [blank,low,atA,enc,rep,Box33BinaryCounter.zero_push]
  rw [h]
  exact never_safe n _ (Safe.lo false [])

#print axioms never_blank

open BB6Coverage

-- Exact D18V6 residual m11.
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,3⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨false,true,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,2⟩
  | (4,false) => some ⟨false,true,1⟩
  | (4,true) => none
  | (5,false) => some ⟨true,true,0⟩
  | (5,true) => some ⟨false,false,5⟩
  | _ => none

def partialTable : PartialMachine := fun s => some (table s)
abbrev project := Box33Source.project false

theorem map_step (m : Machine) (z : BB6Coverage.Config) :
    (rawStep m z).map project =
      match m (readSlot z) with
      | none => none
      | some mv => some (if mv.right then C9Pair.right (Box33Source.q false mv.next) mv.write (project z)
                         else C9Pair.left (Box33Source.q false mv.next) mv.write (project z)) := by
  unfold rawStep
  cases h : m (readSlot z) with
  | none => rfl
  | some mv => simp only [Option.map_some, project, Box33Source.project_applyMove]

theorem project_step (z : BB6Coverage.Config) :
    (rawStep (table) z).map project = step (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run (table) n z).map project = run n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run (table) n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (m : Machine) (hm : compatible (partialTable) m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run (table) n BB6Coverage.blank with
  | none => exact False.elim (never_blank n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V6M11
