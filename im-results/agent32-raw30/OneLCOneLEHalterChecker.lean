import OneLCOneLEHalterCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw30Halter
open BB6Coverage BB6Coverage.Agent31Pump

/-- Finite zipper words are stored as runs of equal bits. No implicit
    extension is performed by the checker: explicit blank padding is
    supplied initially and all prefix reads must succeed. -/
abbrev RWord := List (Bool × Nat)

def decode : RWord → List Bool
  | [] => []
  | (b,n)::xs => bits b n ++ decode xs

def push (b : Bool) (n : Nat) (s : RWord) : RWord :=
  if n=0 then s else
  match s with
  | [] => [(b,n)]
  | (c,m)::xs => if b=c then (b,n+m)::xs else (b,n)::(c,m)::xs

theorem push_sound (b : Bool) (n : Nat) (s : RWord) :
    decode (push b n s) = bits b n ++ decode s := by
  by_cases hn : n=0
  · subst n
    simp [push,bits,rep]
  · cases s with
    | nil => simp [push,hn,decode]
    | cons p xs =>
      rcases p with ⟨c,m⟩
      by_cases h : b=c
      · subst c
        simp [push,hn,decode,bits_add,List.append_assoc]
      · simp [push,hn,h,decode]

def pop (b : Bool) (n : Nat) (s : RWord) : Option RWord :=
  if n=0 then some s else
  match s with
  | [] => none
  | (c,m)::xs =>
    if b=c ∧ n≤m then
      if n=m then some xs else some ((c,m-n)::xs)
    else none

theorem pop_sound (b : Bool) (n : Nat) (s tail : RWord)
    (h : pop b n s = some tail) :
    decode s = bits b n ++ decode tail := by
  by_cases hn : n=0
  · subst n
    simp [pop] at h
    subst tail
    rfl
  · cases s with
    | nil => simp [pop,hn] at h
    | cons p xs =>
      rcases p with ⟨c,m⟩
      by_cases hc : b=c ∧ n≤m
      · obtain ⟨rfl,hle⟩ := hc
        by_cases he : n=m
        · subst m
          simp [pop,hn] at h
          subst tail
          rfl
        · simp [pop,hn,hle,he] at h
          subst tail
          simp only [decode]
          rw [← List.append_assoc,← bits_add,show n+(m-n)=m by omega]
      · simp [pop,hn,hc] at h

def prepend : RWord → RWord → RWord
  | [],s => s
  | (b,n)::p,s => push b n (prepend p s)

def consume : RWord → RWord → Option RWord
  | [],s => some s
  | (b,n)::p,s => (pop b n s).bind (consume p)

theorem prepend_sound (p s : RWord) :
    decode (prepend p s) = decode p ++ decode s := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b,n⟩
    simp only [prepend,push_sound,decode,ih,List.append_assoc]

theorem consume_sound (p s tail : RWord) (h : consume p s=some tail) :
    decode s = decode p ++ decode tail := by
  induction p generalizing s with
  | nil =>
    simp [consume] at h
    subst tail
    rfl
  | cons x xs ih =>
    rcases x with ⟨b,n⟩
    cases hp : pop b n s with
    | none => simp [consume,hp] at h
    | some t =>
      have ht : consume xs t=some tail := by simpa [consume,hp] using h
      rw [pop_sound b n s t hp,ih t ht]
      simp only [decode,List.append_assoc]

structure RZ where
  q : Fin 6
  l : RWord
  r : RWord
  deriving DecidableEq, Repr

def expand (z : RZ) : Z0 := ⟨z.q,decode z.l,decode z.r⟩

structure Rule where
  src : Fin 6
  dst : Fin 6
  lIn : RWord
  rIn : RWord
  lOut : RWord
  rOut : RWord
  cost : Nat

inductive Cmd
  | bulk (t k : Nat)
  | even
  | odd
  | positive (k : Nat)
  | merge (b : Nat)
  | clear
  | query
  deriving DecidableEq, Repr

def rule : Cmd → Rule
  | .bulk t k => ⟨0,0,[(false,1)],[(true,2*t+k+2),(false,1)],
      [(false,1),(true,t)],[(true,k+2),(false,1),(true,t)],t*(2*k+2*t+9)⟩
  | .even => ⟨0,0,[(false,1)],[(true,2),(false,1)],
      [(false,2),(true,1)],[(true,1)],4⟩
  | .odd => ⟨0,2,[(false,1)],[(true,3),(false,1)],
      [],[(false,1),(true,4)],15⟩
  | .positive k => ⟨2,0,[(true,k+1),(false,1)],[],
      [],[(true,k+2)],k+4⟩
  | .merge b => ⟨2,0,[(false,1),(true,b),(false,1)],[(false,1)],
      [],[(true,b+3)],b+8⟩
  | .clear => ⟨0,2,[(true,1)],[],[],[(false,1)],1⟩
  | .query => ⟨0,5,[(false,1)],[(true,1),(false,1)],
      [(false,2),(true,1)],[],2⟩

theorem rule_sound (c : Cmd) (L R : List Bool) :
    run0 table (rule c).cost
      ⟨(rule c).src,decode (rule c).lIn++L,decode (rule c).rIn++R⟩ =
    some ⟨(rule c).dst,decode (rule c).lOut++L,decode (rule c).rOut++R⟩ := by
  have bz : bits false 1 = [false] := rfl
  cases c with
  | bulk t k => simpa only [rule,decode,List.append_nil,List.nil_append,List.append_assoc,bz,List.cons_append,O] using transferMany t k L R
  | even => exact evenRule L R
  | odd => exact oddRule L R
  | positive k => simpa only [rule,decode,List.append_nil,List.nil_append,List.append_assoc,bz,List.cons_append,O] using cPositive k L R
  | merge b => simpa only [rule,decode,List.append_nil,List.nil_append,List.append_assoc,bz,List.cons_append,O] using cMerge b L R
  | clear => exact clearRule L R
  | query => exact queryRule L R

def applyRule (r : Rule) (z : RZ) : Option RZ :=
  if z.q=r.src then do
    let l ← consume r.lIn z.l
    let t ← consume r.rIn z.r
    pure ⟨r.dst,prepend r.lOut l,prepend r.rOut t⟩
  else none

theorem apply_sound (c : Cmd) (z z' : RZ)
    (h : applyRule (rule c) z=some z') :
    run0 table (rule c).cost (expand z)=some (expand z') := by
  by_cases hq : z.q=(rule c).src
  · cases hl : consume (rule c).lIn z.l with
    | none => simp [applyRule,hq,hl] at h
    | some l =>
      cases hr : consume (rule c).rIn z.r with
      | none => simp [applyRule,hq,hl,hr] at h
      | some r =>
        simp [applyRule,hq,hl,hr] at h
        subst z'
        simpa only [expand,hq,consume_sound _ _ _ hl,consume_sound _ _ _ hr,
          prepend_sound] using rule_sound c (decode l) (decode r)
  · simp [applyRule,hq] at h

/-- Select a rule by the current state and run lengths. A selected rule is
    still checked by explicit prefix consumption; malformed inputs fail. -/
def choose (z : RZ) : Option Cmd :=
  match z.q.val,z.l with
  | 0,(true,_)::_ => some .clear
  | 0,(false,_)::_ =>
    match z.r with
    | (true,1)::_ => some .query
    | (true,2)::_ => some .even
    | (true,3)::_ => some .odd
    | (true,n)::_ => if 4≤n then some (.bulk ((n-2)/2) ((n-2)%2)) else none
    | _ => none
  | 2,(true,n)::_ => if 0<n then some (.positive (n-1)) else none
  | 2,(false,n)::xs =>
    if 2≤n then some (.merge 0) else
    match xs with
    | (true,b)::_ => some (.merge b)
    | _ => none
  | _,_ => none

def stepR (z : RZ) : Option (Nat × RZ) := do
  let c ← choose z
  let z' ← applyRule (rule c) z
  pure ((rule c).cost,z')

theorem stepR_sound (z z' : RZ) (n : Nat)
    (h : stepR z=some (n,z')) :
    run0 table n (expand z)=some (expand z') := by
  cases hc : choose z with
  | none => simp [stepR,hc] at h
  | some c =>
    cases ha : applyRule (rule c) z with
    | none => simp [stepR,hc,ha] at h
    | some u =>
      have he : ((rule c).cost,u)=(n,z') := by simpa [stepR,hc,ha] using h
      cases he
      exact apply_sound c z _ ha

def runR : Nat → RZ → Option (Nat × RZ)
  | 0,z => some (0,z)
  | k+1,z => do
    let (n,w) ← stepR z
    let (m,v) ← runR k w
    pure (n+m,v)

theorem runR_sound (k : Nat) (z z' : RZ) (n : Nat)
    (h : runR k z=some (n,z')) :
    run0 table n (expand z)=some (expand z') := by
  induction k generalizing z z' n with
  | zero =>
    have he : (0,z)=(n,z') := by simpa [runR] using h
    cases he
    rfl
  | succ k ih =>
    cases hs : stepR z with
    | none => simp [runR,hs] at h
    | some p =>
      rcases p with ⟨a,u⟩
      cases ht : runR k u with
      | none => simp [runR,hs,ht] at h
      | some p =>
        rcases p with ⟨b,v⟩
        have he : (a+b,v)=(n,z') := by simpa [runR,hs,ht] using h
        cases he
        exact join0 (stepR_sound z u a hs) (ih u _ b ht)

theorem entry (l r : Nat) :
    run0 table 12 ⟨0,bits false (l+2),bits false (r+3)⟩ =
      some ⟨0,bits false l,O 5++bits false r⟩ := by rfl

#print axioms apply_sound
#print axioms runR_sound
#print axioms entry
end BB6.Agent50Raw30Halter
