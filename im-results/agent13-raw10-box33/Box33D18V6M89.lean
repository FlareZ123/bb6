import Box33SourceBridge
import Box17AuditCore

namespace BB6.Agent13.Box33D18V6M89
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable (long : Bool) (a1 e1 : Config → Option Config)
def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => a1 c
  | .B,false => some (left .C true c)
  | .B,true => some (right .F false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (right .B false c)
  | .E,true => if long then some (left .F false c) else e1 c
  | .F,false => some (right .A true c)
  | .F,true => if long then some (left .D true c) else some (left .F false c)

def run : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step long a1 e1 c).bind (run n)

theorem run_add (m n : Nat) (c : Config) :
    run long a1 e1 (m+n) c = (run long a1 e1 m c).bind (run long a1 e1 n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [run]
    cases h : step long a1 e1 c <;> simp [ih]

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


def low (w : List (Bool × Bool)) : Config := atA zeros (push false (push true (enc w)))
def carry (k : Nat) (w : List (Bool × Bool)) : Config :=
  atA (rep true (4*k+1) zeros) (enc w)

def startCost (long : Bool) := if long then 10 else 8
def carryCost (long : Bool) := if long then 12 else 8

theorem start (w : List (Bool × Bool)) :
    run long a1 e1 (startCost long) (low w) = some (carry 0 w) := by
  cases long <;> simp [startCost,run,step,low,atA,carry,rep,left,right,Box33BinaryCounter.zero_push]

theorem clearD (k : Nat) (l r : Stream) :
    run long a1 e1 k (atL .D (rep true k (push false l)) r) =
    some (⟨.D,l,false,rep false k r⟩ : Config) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show k+1=1+k by omega,run_add]
    have h : run long a1 e1 1 (atL .D (rep true (k+1) (push false l)) r) =
        some (atL .D (rep true k (push false l)) (push false r)) := by rfl
    rw [show 1+k=k+1 by omega,h,Option.bind_some,ih]
    rw [show push false r=rep false 1 r by rfl,←rep_add]

theorem clearA (n : Nat) (l r : Stream) :
    run long a1 e1 (3+(n+1)+4)
      (atA (rep true (n+1) (push false l)) (push false r)) =
      some (atA l (push false (push true (rep false n (push true r))))) := by
  rw [run_add,run_add]
  have h : run long a1 e1 3
      (atA (rep true (n+1) (push false l)) (push false r)) =
      some (atL .D (rep true (n+1) (push false l)) (push false (push true r))) := by rfl
  rw [h,Option.bind_some,clearD,Option.bind_some]
  rw [show n+1=1+n by omega,rep_add]
  cases n with
  | zero => rfl
  | succ n =>
    simp [run,step,atA,rep,left,right]
    rw [show push false (push true r) = rep false 1 (push true r) by rfl,←rep_add]
    rfl

theorem carry0 (k : Nat) (a : Bool) (w : List (Bool × Bool)) :
    run long a1 e1 (3+(4*k+1)+4) (carry k ((false,a)::w)) =
    some (low (List.replicate k (false,false) ++ (true,a)::w)) := by
  unfold carry
  simp only [enc,pad]
  have h := clearA long a1 e1 (4*k) zeros (push a (push a (push a (enc w))))
  simp only [Box33BinaryCounter.zero_push] at h
  rw [h,low,enc_zeroes]
  rfl

theorem carry11 (k : Nat) (w : List (Bool × Bool)) :
    run long a1 e1 (carryCost long) (carry k ((true,true)::w)) =
    some (carry (k+1) w) := by
  unfold carry
  rw [show 4*(k+1)+1=(4*k+1)+4 by omega]
  cases long <;> rfl

theorem carry10 (k : Nat) (w : List (Bool × Bool)) :
    run long a1 e1 (3+8+(3+(4*k+2)+4)) (carry k ((true,false)::w)) =
    some (low (List.replicate k (false,false) ++ (false,true)::w)) := by
  rw [run_add,run_add]
  have h : run long a1 e1 3 (carry k ((true,false)::w)) =
      some (atA (push true (push false (rep true (4*k+2) zeros))) (push false (enc w))) := by rfl
  rw [h,Option.bind_some]
  have h2 := clearA long a1 e1 0 (rep true (4*k+2) zeros) (enc w)
  change run long a1 e1 8 (atA (push true (push false (rep true (4*k+2) zeros))) (push false (enc w))) =
      some (atA (rep true (4*k+2) zeros) (push false (push true (push true (enc w))))) at h2
  rw [h2,Option.bind_some]
  have h3 := clearA long a1 e1 (4*k+1) zeros (push true (push true (enc w)))
  simp only [Box33BinaryCounter.zero_push] at h3
  rw [h3,low,enc_zeroes,rep_add]
  rfl

inductive Safe : Config → Prop where
  | lo (w : List (Bool × Bool)) : Safe (low w)
  | ca (k : Nat) (w : List (Bool × Bool)) : Safe (carry k w)

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run long a1 e1 k c=some c' ∧ Safe c' := by
  cases hc with
  | lo w => exact ⟨startCost long,_,by cases long <;> decide,start long a1 e1 w,Safe.ca ..⟩
  | ca k w =>
    cases w with
    | nil =>
      have h : carry k [] = carry k [(false,false)] := by unfold carry; rw [enc_nil]
      rw [h]
      exact ⟨3+(4*k+1)+4,_,by omega,carry0 long a1 e1 k false [],Safe.lo ..⟩
    | cons ab w =>
      rcases ab with ⟨b,a⟩
      cases b
      · exact ⟨3+(4*k+1)+4,_,by omega,carry0 long a1 e1 k a w,Safe.lo ..⟩
      · cases a
        · exact ⟨3+8+(3+(4*k+2)+4),_,by omega,carry10 long a1 e1 k w,Safe.lo ..⟩
        · exact ⟨carryCost long,_,by cases long <;> decide,carry11 long a1 e1 k w,Safe.ca ..⟩

theorem never_safe (n : Nat) (c : Config) (hc : Safe c) : run long a1 e1 n c ≠ none := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    intro h
    obtain ⟨k,c',hk,hr,hc'⟩ := safeProgress long a1 e1 c hc
    by_cases hnk : n ≤ k
    · have he : n+(k-n)=k := by omega
      rw [←he,run_add,h] at hr
      contradiction
    · have he : k+(n-k)=n := by omega
      rw [←he,run_add,hr,Option.bind_some] at h
      exact ih (n-k) (by omega) c' hc' h

def blank : Config := ⟨.A,zeros,false,zeros⟩
theorem blank_entry : run long a1 e1 15 blank = some (low [(true,false)]) := by
  cases long <;> simp [blank,low,atA,enc,pad,run,step,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (n : Nat) : run long a1 e1 n blank ≠ none := by
  intro h
  by_cases hn : n ≤ 15
  · have he : n+(15-n)=15 := by omega
    have hr := blank_entry long a1 e1
    rw [←he,run_add,h] at hr
    contradiction
  · have he : 15+(n-15)=n := by omega
    rw [←he,run_add,blank_entry,Option.bind_some] at h
    exact never_safe long a1 e1 (n-15) _ (Safe.lo [(true,false)]) h

#print axioms never_blank

open BB6Coverage
open Box17 (index decode)

def codes (long : Bool) : List (Option (Fin 25)) :=
  [some 8,if long then some 0 else none,some 11,some 22,some 1,some 13,some 18,some 13,
   some 6,if long then some 21 else none,some 4,some (if long then 15 else 21)]
def partialTable (long : Bool) : PartialMachine := fun s => (codes long |>.getD (index s).val none).map decode

abbrev project := Box33Source.project false
def unknown (mv : Option Move) (c : C9Pair.Config) : Option C9Pair.Config :=
  mv.map fun x => if x.right then C9Pair.right (Box33Source.q false x.next) x.write c
                    else C9Pair.left (Box33Source.q false x.next) x.write c

theorem map_step (m : Machine) (c : BB6Coverage.Config) :
    (rawStep m c).map project = unknown (m (readSlot c)) (project c) := by
  unfold rawStep unknown
  cases ht : m (readSlot c) with
  | none => rfl
  | some mv => simp only [Option.map_some,Box33Source.project_applyMove]

theorem project_step (long : Bool) (m : Machine) (hm : compatible (partialTable long) m) (c : BB6Coverage.Config) :
    (rawStep m c).map project =
      step long (unknown (m (0,true))) (unknown (m (4,true))) (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  have h0 := hm (0,false) (decode 8) (by cases long <;> decide)
  have h2 := hm (1,false) (decode 11) (by cases long <;> decide)
  have h3 := hm (1,true) (decode 22) (by cases long <;> decide)
  have h4 := hm (2,false) (decode 1) (by cases long <;> decide)
  have h5 := hm (2,true) (decode 13) (by cases long <;> decide)
  have h6 := hm (3,false) (decode 18) (by cases long <;> decide)
  have h7 := hm (3,true) (decode 13) (by cases long <;> decide)
  have h8 := hm (4,false) (decode 6) (by cases long <;> decide)
  have h10 := hm (5,false) (decode 4) (by cases long <;> decide)
  have h11 := hm (5,true) (decode (if long then 15 else 21)) (by cases long <;> decide)
  cases long with
  | false =>
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h2,h3,h4,h5,h6,h7,h8,h10,h11] <;> rfl
  | true =>
    have h9 := hm (4,true) (decode 21) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl

theorem project_run (long : Bool) (m : Machine) (hm : compatible (partialTable long) m)
    (n : Nat) (c : BB6Coverage.Config) :
    (BB6Coverage.run m n c).map project =
      run long (unknown (m (0,true))) (unknown (m (4,true))) n (project c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add _ _ _ n 1,←ih]
    simp only [BB6Coverage.run]
    cases ht : BB6Coverage.run m n c with
    | none => rfl
    | some c' =>
      simp only [Option.bind_some,Option.map_some]
      simpa [run] using project_step long m hm c'

theorem compatible_never (long : Bool) (m : Machine) (hm : compatible (partialTable long) m) : NeverHalts m := by
  intro n
  have he := project_run long m hm n BB6Coverage.blank
  have hn : run long (unknown (m (0,true))) (unknown (m (4,true))) n (project BB6Coverage.blank) ≠ none :=
    never_blank _ _ _ n
  cases hr : BB6Coverage.run m n BB6Coverage.blank with
  | none =>
    rw [hr] at he
    exact False.elim (hn he.symm)
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V6M89
