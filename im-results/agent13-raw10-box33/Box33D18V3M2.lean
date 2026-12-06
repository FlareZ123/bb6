import Box33SourceBridge

namespace BB6.Agent13.Box33D18V3M2
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .A true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .F false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .C false c)
  | .E,false => some (left .A true c)
  | .E,true => none
  | .F,false => some (left .E true c)
  | .F,true => some (right .D false c)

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
def atR (q : Q) (l r : Stream) : Config := ⟨q,l,r 0,pop r⟩
def blk (s : Stream) : Stream := push false (push false (push true s))
def pack : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => blk (pack n s)
theorem pack_push (n : Nat) (s : Stream) : pack n (blk s) = pack (n+1) s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,ih]

theorem clearPairs (k : Nat) (l r : Stream) :
    run (2*k) (atL .C (rep true (2*k) l) r) =
      some (atL .C l (rep false (2*k) r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,run_add,rep_add]
    have h : run 2 (atL .C (rep true 2 (rep true (2*k) l)) r) =
        some (atL .C (rep true (2*k) l) (rep false 2 r)) := rfl
    rw [h,Option.bind_some,ih,← rep_add,show 2*k+2=2+2*k by omega]

theorem leftPack (b : Nat) (r : Stream) :
    run (5*b+9) ⟨.B,rep true 2 (pack b zeros),false,r⟩ =
      some ⟨.A,zeros,false,push true (push true (pack (b+1) r))⟩ := by
  induction b generalizing r with
  | zero => rfl
  | succ b ih =>
    rw [show 5*(b+1)+9=5+(5*b+9) by omega,run_add]
    have h : run 5 ⟨.B,rep true 2 (pack (b+1) zeros),false,r⟩ =
        some ⟨.B,rep true 2 (pack b zeros),false,blk r⟩ := rfl
    rw [h,Option.bind_some,ih,pack_push]

theorem rightPack (b : Nat) (l r : Stream) :
    run (5*b) ⟨.A,l,false,push true (push true (pack b r))⟩ =
      some ⟨.A,pack b l,false,push true (push true r)⟩ := by
  induction b generalizing l with
  | zero => rfl
  | succ b ih =>
    rw [show 5*(b+1)=5+5*b by omega,run_add]
    have h : run 5 ⟨.A,l,false,push true (push true (pack (b+1) r))⟩ =
        some ⟨.A,blk l,false,push true (push true (pack b r))⟩ := rfl
    rw [h,Option.bind_some,ih,pack_push]

def B0 (a b : Nat) (r : Stream) : Config := ⟨.B,rep true a (pack b zeros),false,r⟩
def B (a b : Nat) (r : Stream) : Config := atR .B (rep true a (pack b zeros)) r

theorem evenEntry (k b : Nat) (r : Stream) :
    run (2*k+7) (B0 (2*k+4) (b+1) r) =
      some (B0 2 b (rep false (2*k+4) (push true r))) := by
  rw [show 2*k+7=1+(2*k+4)+2 by omega,run_add,run_add]
  have h : run 1 (B0 (2*k+4) (b+1) r) =
      some (atL .C (rep true (2*k+4) (pack (b+1) zeros)) (push true r)) := rfl
  rw [h,Option.bind_some,show 2*k+4=2*(k+2) by omega,clearPairs,Option.bind_some]
  rfl

theorem evenFinal (k b : Nat) (r : Stream) :
    run 13 ⟨.A,pack (b+1) zeros,false,
      push true (push true (rep false (2*k+4) (push true r)))⟩ =
      some (B 4 (b+2) (rep false (2*k) (push true r))) := by rfl

theorem evenMacro (k b : Nat) (r : Stream) :
    run (2*k+34+10*b) (B0 (2*k+4) (b+1) r) =
      some (B 4 (b+2) (rep false (2*k) (push true r))) := by
  rw [show 2*k+34+10*b=(2*k+7)+(5*b+9)+(5*(b+1))+13 by omega,
      run_add,run_add,run_add,evenEntry,Option.bind_some,B0,leftPack,Option.bind_some,
      rightPack,Option.bind_some,evenFinal]

theorem oddEntry (k b : Nat) (r : Stream) :
    run (2*k+24) (B0 (2*k+5) (b+1) r) =
      some (B0 2 b (push false (push false (push false (push true
          (rep false (2*k+1) (push true r))))))) := by
  rw [show 2*k+24=1+(2*k+4)+1+18 by omega,run_add,run_add,run_add]
  have h : run 1 (B0 (2*k+5) (b+1) r) =
      some (atL .C (rep true (2*k+4) (push true (pack (b+1) zeros))) (push true r)) := by
    unfold B0
    rw [show 2*k+5=(2*k+4)+1 by omega,rep_add]
    rfl
  rw [h,Option.bind_some,show 2*k+4=2*(k+2) by omega,clearPairs,Option.bind_some]
  rfl

theorem oddFinal (k b : Nat) (r : Stream) :
    run 14 ⟨.A,pack (b+1) zeros,false,
      push true (push true (push false (push false (push false (push true
        (rep false (2*k+1) (push true r)))))))⟩ =
      some (B 5 (b+2) (rep false (2*k) (push true r))) := by rfl

theorem oddMacro (k b : Nat) (r : Stream) :
    run (2*k+52+10*b) (B0 (2*k+5) (b+1) r) =
      some (B 5 (b+2) (rep false (2*k) (push true r))) := by
  rw [show 2*k+52+10*b=(2*k+24)+(5*b+9)+5*(b+1)+14 by omega,
      run_add,run_add,run_add,oddEntry,Option.bind_some,B0,leftPack,Option.bind_some,
      rightPack,Option.bind_some,oddFinal]

-- Right words are finite concatenations of 00 and 1, with a blank tail.
def enc : List Bool → Stream
  | [] => zeros
  | false::w => push false (push false (enc w))
  | true::w => push true (enc w)

theorem enc_zeroes (k : Nat) (w : List Bool) :
    enc (List.replicate k false ++ w) = rep false (2*k) (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 2*(k+1)=2*k+2 by omega]
    rfl

def baseLen (odd : Bool) : Nat := if odd then 5 else 4
def base0 (odd : Bool) (b : Nat) (w : List Bool) : Config :=
  B0 (baseLen odd) (b+1) (push false (enc w))
def base1 (odd : Bool) (b : Nat) (w : List Bool) : Config :=
  B (baseLen odd) (b+1) (push true (push false (enc w)))
def large (a b : Nat) (w : List Bool) : Config :=
  B0 a (b+1) (enc w)

inductive Safe : Config → Prop where
  | evenBase (odd : Bool) (b : Nat) (w : List Bool) : Safe (base0 odd b w)
  | oneBase (odd : Bool) (b : Nat) (w : List Bool) : Safe (base1 odd b w)
  | high (a b : Nat) (w : List Bool) (ha : 6 ≤ a) : Safe (large a b w)

theorem largeEven (k b : Nat) (w : List Bool) :
    run (2*(k+1)+34+10*b) (large (2*(k+1)+4) b w) =
      some (base0 false (b+1) (List.replicate k false ++ true::w)) := by
  unfold large
  rw [evenMacro,base0,enc_zeroes]
  rfl

theorem largeOdd (k b : Nat) (w : List Bool) :
    run (2*(k+1)+52+10*b) (large (2*(k+1)+5) b w) =
      some (base0 true (b+1) (List.replicate k false ++ true::w)) := by
  unfold large
  rw [oddMacro,base0,enc_zeroes]
  rfl

theorem baseNext (odd : Bool) (b : Nat) (w : List Bool) :
    run (if odd then 52+10*b else 34+10*b) (base0 odd b w) =
      some (base1 odd (b+1) w) := by
  cases odd
  · exact evenMacro 0 b (push false (enc w))
  · exact oddMacro 0 b (push false (enc w))

theorem rightWalk (w : List Bool) (a b : Nat) :
    ∃ j w', run (j+1) (atR .A (rep true a (pack (b+1) zeros)) (enc w)) =
      some (large (a+j+1) b w') := by
  induction w generalizing a with
  | nil => exact ⟨0,[],rfl⟩
  | cons h w ih =>
    cases h
    · exact ⟨0,w,rfl⟩
    · obtain ⟨j,w',hr⟩ := ih (a+1)
      refine ⟨j+1,w',?_⟩
      rw [show j+1+1=1+(j+1) by omega,run_add]
      have h : run 1 (atR .A (rep true a (pack (b+1) zeros)) (enc (true::w))) =
          some (atR .A (rep true (a+1) (pack (b+1) zeros)) (enc w)) := rfl
      rw [h,Option.bind_some,hr,show a+1+j+1=a+(j+1)+1 by omega]

theorem oneEntry (odd : Bool) (b : Nat) (w : List Bool) :
    run 6 (base1 odd b w) =
      some (atR .A (rep true (baseLen odd+2) (pack (b+1) zeros)) (enc w)) := by
  cases odd <;> rfl

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ n c', 0<n ∧ run n c=some c' ∧ Safe c' := by
  cases hc with
  | evenBase odd b w =>
    refine ⟨(if odd then 52+10*b else 34+10*b),base1 odd (b+1) w,?_,baseNext odd b w,Safe.oneBase ..⟩
    cases odd <;> simp <;> omega
  | oneBase odd b w =>
    obtain ⟨j,w',hr⟩ := rightWalk w (baseLen odd+2) b
    refine ⟨6+(j+1),large (baseLen odd+2+j+1) b w',by omega,?_,Safe.high _ _ _ ?_⟩
    · rw [run_add,oneEntry,Option.bind_some,hr]
    · cases odd <;> simp [baseLen] <;> omega
  | high a b w ha =>
    by_cases h : a%2=0
    · let k := (a-6)/2
      have hk : a=2*(k+1)+4 := by dsimp [k]; omega
      refine ⟨2*(k+1)+34+10*b,base0 false (b+1) (List.replicate k false ++ true::w),by omega,?_,Safe.evenBase ..⟩
      conv => lhs; arg 2; rw [hk]
      exact largeEven k b w
    · let k := (a-7)/2
      have hk : a=2*(k+1)+5 := by dsimp [k]; omega
      refine ⟨2*(k+1)+52+10*b,base0 true (b+1) (List.replicate k false ++ true::w),by omega,?_,Safe.evenBase ..⟩
      conv => lhs; arg 2; rw [hk]
      exact largeOdd k b w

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
theorem entry : run 18 blank = some (base0 false 0 []) := by
  simp [run,step,blank,base0,baseLen,B0,enc,pack,blk,rep,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro hn
  have hr := entry
  by_cases hlt : n < 18
  · have h := run_add n (18-n) blank
    rw [show n+(18-n)=18 by omega,hr,hn] at h
    contradiction
  · have h := run_add 18 (n-18) blank
    rw [show 18+(n-18)=n by omega,hn,hr] at h
    exact never_safe (n-18) _ (Safe.evenBase false 0 []) h.symm

#print axioms never_blank

open BB6Coverage

-- Exact Box17 encoding: [8,4,11,22,1,13,18,9,3,0,19,14].
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,0⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨false,true,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,2⟩
  | (4,false) => some ⟨true,false,0⟩
  | (4,true) => none
  | (5,false) => some ⟨true,false,4⟩
  | (5,true) => some ⟨false,true,3⟩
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
    (rawStep table z).map project = step (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run table n z).map project = run n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run table n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run table n BB6Coverage.blank with
  | none => exact False.elim (never_blank n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V3M2
