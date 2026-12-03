import Raw132LDRunBridge
import Agent46CanonicalCut

namespace BB6.Agent2Raw132LCPairCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132LDRunBridge (bits Equiv equiv_refl equiv_symm equiv_trans equiv_run bits_head_eq bits_tail_eq)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- false: 2551, D1=0LE; true: 7170, D1=1LE. E1 is the sole hole. -/
def table (v : Bool) : PartialMachine :=
  FAR.fromCodes [7,10,11,3,13,20,17,if v then 18 else 16,10,24,5,22]

inductive Digit | a | b | c | d
  deriving DecidableEq, Repr

def code : Digit → List Bool
  | .a => [false,false]
  | .b => [false,true]
  | .c => [true,false]
  | .d => [true,true]

def enc : List Digit → List Bool
  | [] => []
  | x::w => code x ++ enc w

def AllA : List Digit → Prop
  | [] => True
  | .a::w => AllA w
  | _ => False

def CD : List Digit → Prop
  | .c::_ => True
  | .d::_ => True
  | _ => False

/-- At each a/c digit the suffix is either blank or starts in c/d.
    Arbitrary terminal a padding is allowed. -/
def Good : List Digit → Prop
  | [] => True
  | .a::w => Good w ∧ (AllA w ∨ CD w)
  | .b::w => Good w
  | .c::w => Good w ∧ (AllA w ∨ CD w)
  | .d::w => Good w

def high (b : Bool) : Digit := if b then .d else .c
def low (b : Bool) : Digit := if b then .b else .a
theorem enc_high (b : Bool) (w : List Digit) :
    enc (high b :: w) = true::b::enc w := by cases b <;> rfl
theorem enc_low (b : Bool) (w : List Digit) :
    enc (low b :: w) = false::b::enc w := by cases b <;> rfl
theorem goodLow (b : Bool) (w : List Digit) (h : Good (high b::w)) :
    Good (low b::w) := by cases b <;> exact h
theorem goodC (b : Bool) (w : List Digit) (h : Good (high b::w)) :
    Good (.c::high b::w) := ⟨h,Or.inr (by cases b <;> trivial)⟩

def ds : Nat → List Digit → List Digit
  | 0,w => w
  | n+1,w => .d::ds n w

def O (n : Nat) : List Bool := List.replicate n true

theorem ones_snoc (n : Nat) (R : List Bool) :
    O n ++ true::R = O (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::(O n ++ true::R) = true::(O (n+1) ++ R)
    rw [ih]

theorem enc_ds (n : Nat) (w : List Digit) :
    enc (ds n w) = O (2*n) ++ enc w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change true::true::enc (ds n w) = true::true::(O (2*n) ++ enc w)
    rw [ih]

theorem goodDs (n : Nat) (w : List Digit) (h : Good w) :
    Good (ds n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

theorem bits_allA (w : List Digit) (h : AllA w) : bits (enc w) = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | a =>
      have h' : AllA w := h
      change bits (false::false::enc w) = 0
      simp [bits, ih h', Bool.toNat]
    | b => exact False.elim h
    | c => exact False.elim h
    | d => exact False.elim h

theorem bits_append_congr (p : List Bool) {a b : List Bool}
    (h : bits a = bits b) : bits (p++a) = bits (p++b) := by
  induction p with
  | nil => exact h
  | cons x xs ih => simp only [List.cons_append,bits,ih]

/-- A at the current pair, with the fixed left marker and k scanned pairs. -/
def cfgBits (k : Nat) (r : List Bool) : Z0 :=
  ⟨0,r.headD false :: (O (2*k+1) ++ [false]),r.tail⟩
def cfg (k : Nat) (w : List Digit) : Z0 := cfgBits k (enc w)

theorem cfgBits_equiv (k : Nat) {a b : List Bool}
    (h : bits a = bits b) : Equiv (cfgBits k a) (cfgBits k b) :=
  ⟨rfl,congrArg (fun x => bits (x::(O (2*k+1)++[false]))) (bits_head_eq h),bits_tail_eq h⟩

theorem scan (v : Bool) (k : Nat) (w : List Digit) :
    run0 (table v) 2 (cfg k (.b::w)) = some (cfg (k+1) w) := by
  have e : O (2*(k+1)+1) = true::true::O (2*k+1) := by
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
    rfl
  unfold cfg cfgBits
  rw [e]
  cases v <;> rfl

theorem base_one (v b : Bool) (R : List Bool) :
    run0 (table v) 8 (cfgBits 0 (true::b::R)) =
      some (cfgBits 0 (false::b::R)) := by cases v <;> rfl

theorem turn_one (v : Bool) (k : Nat) (b : Bool) (R : List Bool) :
    run0 (table v) 2 (cfgBits (k+1) (true::b::R)) =
      some ⟨5,O (2*k+2)++[false],false::true::b::R⟩ := by
  have e : O (2*(k+1)+1) = true::O (2*k+2) := by
    rw [show 2*(k+1)+1=(2*k+2)+1 by omega]
    rfl
  unfold cfgBits
  rw [e]
  cases v <;> rfl

theorem turn_zero (v : Bool) (k : Nat) (b : Bool) (R : List Bool) :
    run0 (table v) 3 (cfgBits k (false::false::true::b::R)) =
      some ⟨5,O (2*k+3)++[false],false::b::R⟩ := by
  have e : O (2*k+3) = true::true::O (2*k+1) := by rfl
  rw [e]
  cases v <;> rfl

theorem turn_empty (v : Bool) (k : Nat) :
    run0 (table v) 12 (cfgBits k []) =
      some ⟨5,O (2*k+2)++[false],[false,true,v,v]⟩ := by
  have e : O (2*k+2) = true::O (2*k+1) := by rfl
  rw [e]
  cases v <;> rfl

theorem f_one (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨5,true::L,R⟩ = some ⟨5,L,true::R⟩ := by cases v <;> rfl

theorem f_sweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨5,O n ++ L,R⟩ = some ⟨5,L,O n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (f_one v (O n++L) R) (ih (true::R))
    rw [show 1+n=n+1 by omega, ones_snoc] at H
    exact H

theorem f_finish (v : Bool) (R : List Bool) :
    run0 (table v) 2 ⟨5,[false],true::true::R⟩ =
      some (cfgBits 0 (true::R)) := by cases v <;> rfl

theorem f_return (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (n+4) ⟨5,O (n+2)++[false],R⟩ =
      some (cfgBits 0 (O (n+1)++R)) := by
  have h := f_sweep v (n+2) [false] R
  have e : O (n+2)++R = true::true::(O n++R) := by rfl
  rw [e] at h
  have H := join0 h (f_finish v (O n++R))
  rw [show n+2+2=n+4 by omega] at H
  exact H

def ReachesGood (v : Bool) (k : Nat) (w : List Digit) : Prop :=
  ∃ (n : Nat) (u : List Digit) (z : Z0), 0<n ∧ Good u ∧
    run0 (table v) n (cfg k w) = some z ∧ Equiv z (cfg 0 u)

def blankOut (v : Bool) : List Digit :=
  if v then [.c,.d,.c] else [.c,.c]

theorem blank_eqv (v : Bool) (k : Nat) :
    Equiv (cfgBits 0 (O (2*k+1)++[false,true,v,v]))
      (cfg 0 (ds k (blankOut v))) := by
  unfold cfg
  apply cfgBits_equiv
  rw [enc_ds, ← ones_snoc (2*k) [false,true,v,v]]
  apply bits_append_congr
  cases v <;> rfl

theorem finishBlank (v : Bool) (k : Nat) (w : List Digit) (ha : AllA w) :
    ReachesGood v k w := by
  have h := join0 (turn_empty v k) (f_return v (2*k) [false,true,v,v])
  have e : Equiv (cfgBits k []) (cfg k w) :=
    cfgBits_equiv k (by exact (bits_allA w ha).symm)
  obtain ⟨z,hz,he⟩ := equiv_run (table v) _ e h
  have hg : Good (blankOut v) := by cases v <;> simp [blankOut,Good,AllA,CD]
  exact ⟨_,ds k (blankOut v),z,by omega,goodDs k _ hg,hz,
    equiv_trans (equiv_symm he) (blank_eqv v k)⟩

theorem finishHigh (v : Bool) (k : Nat) (b : Bool) (w : List Digit)
    (h : Good (high b::w)) : ReachesGood v k (high b::w) := by
  cases k with
  | zero =>
    have hr := base_one v b (enc w)
    exact ⟨8,low b::w,cfg 0 (low b::w),by decide,goodLow b w h,
      by simpa only [cfg,enc_high,enc_low] using hr,equiv_refl _⟩
  | succ k =>
    have h1 := turn_one v k b (enc w)
    have h2 := f_return v (2*k) (false::true::b::enc w)
    have H := join0 h1 h2
    have e : enc (ds k (.c::high b::w)) =
        O (2*k+1)++false::true::b::enc w := by
      rw [enc_ds, ← ones_snoc (2*k) (false::true::b::enc w)]
      change O (2*k)++(true::false::enc (high b::w)) =
        O (2*k)++true::false::true::b::enc w
      rw [enc_high]
    exact ⟨2+(2*k+4),ds k (.c::high b::w),cfg 0 (ds k (.c::high b::w)),by omega,
      goodDs k _ (goodC b w h),by simpa only [cfg,enc_high,e] using H,equiv_refl _⟩

theorem finishAHigh (v : Bool) (k : Nat) (b : Bool) (w : List Digit)
    (h : Good (high b::w)) : ReachesGood v k (.a::high b::w) := by
  have h1 := turn_zero v k b (enc w)
  have h2 := f_return v (2*k+1) (false::b::enc w)
  have H := join0 h1 h2
  have e : enc (ds (k+1) (low b::w)) =
      O (2*k+2)++false::b::enc w := by
    rw [enc_ds,enc_low,show 2*(k+1)=2*k+2 by omega]
  have ei : enc (.a::high b::w) = false::false::true::b::enc w := by
    change false::false::enc (high b::w) = _
    rw [enc_high]
  exact ⟨3+(2*k+1+4),ds (k+1) (low b::w),cfg 0 (ds (k+1) (low b::w)),by omega,
    goodDs (k+1) _ (goodLow b w h),by simpa only [cfg,ei,e] using H,equiv_refl _⟩

theorem finishAll (v : Bool) (k : Nat) (w : List Digit) (h : Good w) :
    ReachesGood v k w := by
  induction w generalizing k with
  | nil => exact finishBlank v k [] trivial
  | cons x w ih =>
    cases x with
    | a =>
      rcases h with ⟨hg,ha | hc⟩
      · exact finishBlank v k (.a::w) ha
      · cases w with
        | nil => exact False.elim hc
        | cons d w =>
          cases d with
          | a => exact False.elim hc
          | b => exact False.elim hc
          | c => exact finishAHigh v k false w hg
          | d => exact finishAHigh v k true w hg
    | b =>
      obtain ⟨n,u,z,hn,hg,hr,he⟩ := ih (k+1) h
      exact ⟨2+n,u,z,by omega,hg,join0 (scan v k w) hr,he⟩
    | c => exact finishHigh v k false w h
    | d => exact finishHigh v k true w h

def seed (v : Bool) : List Digit := if v then [.b,.d] else [.b]

theorem entry (v : Bool) :
    ∃ z, run0 (table v) 15 ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg 0 (seed v)) := by
  cases v <;> exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem live (v : Bool) (k : Nat) :
    ∃ (t : Nat) (w : List Digit) (z : Z0), k ≤ t ∧ Good w ∧
      run0 (table v) t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg 0 w) := by
  induction k with
  | zero =>
    obtain ⟨z,hr,he⟩ := entry v
    exact ⟨15,seed v,z,by omega,by cases v <;> simp [seed,Good,AllA,CD],hr,he⟩
  | succ k ih =>
    obtain ⟨t,w,z,ht,hg,hr,he⟩ := ih
    obtain ⟨n,u,z',hn,hg',hr',he'⟩ := finishAll v 0 w hg
    obtain ⟨z'',hr'',he''⟩ := equiv_run (table v) n (equiv_symm he) hr'
    exact ⟨t+n,u,z'',by omega,hg',join0 hr hr'',equiv_trans (equiv_symm he'') he'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,z,ht,_,hr,_⟩ := live v n
  have hz : (zrun (table v) t start).map project = some z := (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound (table v) m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed zz) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never v m hm)

theorem cover2551 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,10,11,3,13,20,17,16,10,24,5,22]) := cover false B
theorem cover7170 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,10,11,3,13,20,17,18,10,24,5,22]) := cover true B

#print axioms finishAll
#print axioms cover2551
#print axioms cover7170
end BB6.Agent2Raw132LCPairCounter
