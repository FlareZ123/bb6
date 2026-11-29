import Raw56LE24475Macros

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE24475
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact finite words, including explicit trailing zeros. The run counts
    are compressed Naturals; none of the checker unfolds a decoded word. -/
abbrev Runs := List (Bool × Nat)
abbrev Words := Runs × Runs

def decode : Runs → List Bool
  | [] => []
  | (b,n)::r => rep [b] n ++ decode r

def prepend (b : Bool) (n : Nat) (r : Runs) : Runs :=
  if n=0 then r else
  match r with
  | [] => [(b,n)]
  | (c,k)::s => if b=c then (b,n+k)::s else (b,n)::(c,k)::s

theorem decodePrepend (b : Bool) (n : Nat) (r : Runs) :
    decode (prepend b n r) = rep [b] n ++ decode r := by
  cases n with
  | zero => rfl
  | succ n =>
    cases r with
    | nil => simp only [prepend,Nat.succ_ne_zero,ite_false,decode]
    | cons x s =>
      obtain ⟨c,k⟩ := x
      by_cases h : b=c
      · subst c
        simp only [prepend,Nat.succ_ne_zero,ite_false,ite_true,decode,repAdd,List.append_assoc]
      · simp only [prepend,Nat.succ_ne_zero,ite_false,h,decode]

def norm : Runs → Runs
  | [] => []
  | (b,n)::r => prepend b n (norm r)

theorem decodeNorm (r : Runs) : decode (norm r) = decode r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨b,n⟩ := x
    simp only [norm,decodePrepend,ih,decode]

def normalize (c : Words) : Words := (norm c.1,norm c.2)
def cfg (c : Words) : Z0 := E (decode c.1) (decode c.2)

theorem cfgNorm (c : Words) : cfg (normalize c) = cfg c := by
  cases c
  simp only [cfg,normalize,decodeNorm]

/-- Either the implicit left blank, or an explicit zero over an arbitrary
    finite left tail. These are intentionally not identified. -/
inductive Frame where
  | root
  | part (r : Runs)
  deriving DecidableEq, Repr

def Frame.word : Frame → Runs
  | .root => []
  | .part r => (false,1)::r

def Frame.rest : Frame → Runs
  | .root => []
  | .part r => r

theorem Frame.head (f : Frame) : (decode f.word).headD false = false := by
  cases f <;> rfl

theorem Frame.tail (f : Frame) : (decode f.word).tail = decode f.rest := by
  cases f <;> rfl

inductive Pop where
  | root
  | part (a : Nat) (r : Runs)
  deriving DecidableEq, Repr

def Pop.frame : Pop → Frame
  | .root => .root
  | .part a r => .part ((true,a)::r)

def Pop.count : Pop → Nat
  | .root => 0
  | .part a _ => a

def Pop.rest : Pop → Runs
  | .root => []
  | .part _ r => r

theorem Pop.tail (p : Pop) :
    (decode p.frame.word).tail = T p.count ++ decode p.rest := by
  cases p <;> rfl

def gap (k : Nat) : Option Runs → Runs
  | none => []
  | some r => (false,k)::r

def residual : Option Runs → Runs
  | none => []
  | some r => r

/-- Each constructor is an actual original-machine macro, not an
    externally asserted edge. Its arguments specify both endpoint words. -/
inductive Act where
  | large (p : Pop) (r : Runs)
  | near3 (f : Frame) (r : Runs)
  | two (f : Frame) (n : Nat) (r : Option Runs)
  | long1 (p : Pop) (n : Nat) (r : Option Runs)
  | short1 (f : Frame) (n : Nat) (r : Runs)
  | short2 (f : Frame) (n : Nat) (r : Runs)
  | repeatFinite (q n : Nat) (l r : Runs)
  | repeatRoot (q n : Nat) (r : Runs)
  | repeatEnd (q n : Nat) (l : Runs)
  deriving Repr

def Act.before : Act → Words
  | .large p r => (p.frame.word,(false,3)::r)
  | .near3 f r => (f.word,(false,2)::(true,1)::r)
  | .two f n r => (f.word,(false,1)::(true,n+1)::gap 4 r)
  | .long1 p n r => (p.frame.word,(true,n)::gap 3 r)
  | .short1 f n r => (f.word,(true,n)::(false,1)::(true,2)::r)
  | .short2 f n r => (f.word,(true,n)::(false,2)::(true,1)::r)
  | .repeatFinite q n l r => ((false,q)::l,(true,n)::(false,3*q)::r)
  | .repeatRoot q n r => ([],(true,n)::(false,3*q)::r)
  | .repeatEnd q n l => ((false,q)::l,[(true,n)])

def Act.after : Act → Words
  | .large p r => (p.rest,(false,p.count)::(true,4)::r)
  | .near3 f r => ((false,2)::(true,1)::f.rest,(true,1)::r)
  | .two f n r => ((false,1)::(true,n+1)::f.rest,(false,2)::(true,3)::residual r)
  | .long1 p n r => (p.rest,(false,p.count)::(true,n+4)::residual r)
  | .short1 f n r => ((false,n+1)::(true,1)::f.rest,(false,1)::(true,1)::r)
  | .short2 f n r => ((false,n+2)::(true,1)::f.rest,(true,1)::r)
  | .repeatFinite q n l r => (l,(true,n+4*q)::r)
  | .repeatRoot q n r => ([],(true,n+4*q)::r)
  | .repeatEnd q n l => (l,[(true,n+4*q)])

theorem Act.sound (a : Act) : Reach (cfg a.before) (cfg a.after) := by
  cases a with
  | large p r =>
    have h := largeCore (decode p.frame.word) (decode r) p.frame.head
    rw [Pop.tail] at h
    exact reachTrans (ofRun h) (ofRun (erase p.count (decode p.rest) (T 4++decode r)))
  | near3 f r =>
    have h := LE24475.near3 (decode f.word) (decode r) f.head
    rw [Frame.tail] at h
    exact ofRun h
  | two f n r =>
    cases r with
    | none =>
      have h := twoEnd n (decode f.word) f.head
      rw [Frame.tail] at h
      change Reach (E (decode f.word) (false::(T (n+1)++[])))
        (E (false::(T (n+1)++decode f.rest)) (Zs 2++(T 3++[])))
      simpa only [List.append_nil,List.append_assoc] using ofRun h
    | some r =>
      have h := twoFinite n (decode f.word) (decode r) f.head
      rw [Frame.tail] at h
      change Reach (E (decode f.word) (false::(T (n+1)++(Zs 4++decode r))))
        (E (false::(T (n+1)++decode f.rest)) (Zs 2++(T 3++decode r)))
      simpa only [List.append_assoc] using ofRun h
  | long1 p n r =>
    cases r with
    | none =>
      have h := longEnd n (decode p.frame.word) p.frame.head
      rw [Pop.tail] at h
      have hh := reachTrans (ofRun h) (ofRun (erase p.count (decode p.rest) (T (n+4))))
      simpa only [Act.before,Act.after,cfg,gap,residual,decode,List.append_nil,List.append_assoc] using hh
    | some r =>
      have h := longFinite n (decode p.frame.word) (decode r) p.frame.head
      rw [Pop.tail] at h
      exact reachTrans (ofRun h) (ofRun (erase p.count (decode p.rest) (T (n+4)++decode r)))
  | short1 f n r =>
    have h := LE24475.short1 n (decode f.word) (decode r) f.head
    rw [Frame.tail] at h
    exact ofRun h
  | short2 f n r =>
    have h := LE24475.short2 n (decode f.word) (decode r) f.head
    rw [Frame.tail] at h
    exact ofRun h
  | repeatFinite q n l r =>
    exact LE24475.repeatFinite q n (decode l) (decode r)
  | repeatRoot q n r =>
    exact LE24475.repeatRoot q n (decode r)
  | repeatEnd q n l =>
    simpa only [Act.before,Act.after,cfg,decode,List.append_nil] using
      LE24475.repeatEnd q n (decode l)

/-- Only run counts and short lists are evaluated by this checker.
    A successful replay is sound regardless of how its data was generated. -/
def replay : List Act → Words → Option Words
  | [],c => some c
  | a::as,c =>
    if normalize a.before = normalize c then replay as (normalize a.after) else none

theorem replaySound (as : List Act) (c d : Words)
    (h : replay as c = some d) : Reach (cfg c) (cfg d) := by
  induction as generalizing c d with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    subst d
    exact reachRefl _
  | cons a as ih =>
    unfold replay at h
    split at h
    · rename_i he
      have hc : cfg a.before = cfg c := by
        rw [← cfgNorm a.before,← cfgNorm c,he]
      have hs := a.sound
      rw [hc,← cfgNorm a.after] at hs
      exact reachTrans hs (ih _ _ h)
    · simp at h

#print axioms Act.sound
#print axioms replaySound
end BB6.Agent4Raw56.LE24475
