import Std

namespace BB6.Agent30R39RepeatFeed

abbrev Word := List Nat
abbrev Result := Nat × Word × Nat
abbrev Trans := Nat → Nat → Option Result

/-- Finite deterministic letter transduction with additive exact primitive cost. -/
def feed (tr : Trans) (q : Nat) : Word → Option Result
  | [] => some (q, [], 0)
  | b::w => do
      let (q',v,c) ← tr q b
      let (q'',v',c') ← feed tr q' w
      pure (q'',v++v',c+c')

def rep (u : Word) : Nat → Word
  | 0 => []
  | k+1 => u ++ rep u k

theorem feed_append (tr : Trans) (q r s : Nat) (x y u v : Word) (a b : Nat)
    (hx : feed tr q x = some (r,u,a)) (hy : feed tr r y = some (s,v,b)) :
    feed tr q (x++y) = some (s,u++v,a+b) := by
  induction x generalizing q u a with
  | nil => simp [feed] at hx; obtain ⟨rfl,rfl,rfl⟩ := hx; simpa using hy
  | cons c x ih =>
    simp only [feed] at hx
    cases ht : tr q c with
    | none => simp [ht] at hx
    | some t =>
      obtain ⟨q',w,d⟩ := t
      cases hf : feed tr q' x with
      | none => simp [ht,hf] at hx
      | some z =>
        obtain ⟨q'',w',d'⟩ := z
        simp [ht,hf] at hx
        obtain ⟨rfl,rfl,rfl⟩ := hx
        have hi := ih q' w' d' hf
        simp [feed,ht,hi,List.append_assoc,Nat.add_assoc]

theorem feed_repeat (tr : Trans) (q : Nat) (u v : Word) (c : Nat)
    (h : feed tr q u = some (q,v,c)) (k : Nat) :
    feed tr q (rep u k) = some (q,rep v k,c*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := feed_append tr q q q u (rep u k) v (rep v k) c (c*k) h ih
    simpa [rep, Nat.mul_succ, Nat.add_comm] using hp

/-- Three literal feed checks prove the complete sweep for every natural k. -/
theorem feed_family (tr : Trans) (q p r : Nat) (P U S a v b : Word) (ca cv cb : Nat)
    (hP : feed tr q P = some (p,a,ca))
    (hU : feed tr p U = some (p,v,cv))
    (hS : feed tr p S = some (r,b,cb)) (k : Nat) :
    feed tr q (P ++ rep U k ++ S) = some (r,a ++ rep v k ++ b,ca+cv*k+cb) := by
  have h1 := feed_append tr q p p P (rep U k) a (rep v k) ca (cv*k) hP (feed_repeat tr p U v cv hU k)
  exact feed_append tr q p r (P ++ rep U k) S (a ++ rep v k) b (ca+cv*k) cb h1 hS

theorem rotate (a : Nat) (u : Word) (k : Nat) :
    rep (a::u) k ++ [a] = a :: rep (u++[a]) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep,List.append_assoc,ih]

#print axioms feed_family
#print axioms rotate

-- Letter 2 is the section marker. Parser states 0/1 are before/after,
-- 2 empty, 3 '0', 4 '1', 5 '00', 6 '01', 7 '010', 8 '011'.
def common : Trans
  | 0, 0 => some (0,[0],0) | 0, 1 => some (0,[1],0)
  | 0, 2 => some (2,[],0)
  | 1, 0 => some (1,[0],0) | 1, 1 => some (1,[1],0)
  | 2, 0 => some (3,[],0) | 2, 1 => some (4,[],0)
  | 3, 0 => some (5,[],0) | 3, 1 => some (6,[],0)
  | _, _ => none

def transC : Trans
  | 4, 0 => some (1,[2,1],2) | 4, 1 => some (2,[1,1],2)
  | 5, 0 => some (1,[1,2,1],5) | 5, 1 => some (2,[1,1,1],5)
  | 6, 0 => some (7,[],0) | 6, 1 => some (2,[0,0,1],3)
  | 7, 0 => some (1,[1,1,2,1],10) | 7, 1 => some (2,[1,1,1,1],10)
  | q,b => common q b

def transT : Trans
  | 4, 0 => some (1,[1,2,1,1],8) | 4, 1 => some (2,[1,0],6)
  | 5, 0 => some (1,[1,1,2,1,1],13) | 5, 1 => some (2,[1,1,0],11)
  | 6, 1 => some (8,[],0)
  | 8, 0 => some (1,[0,1,1,2,1,1],6) | 8, 1 => some (2,[0,1,1,0],4)
  | q,b => common q b

structure Sym where
  P : Word
  U : Word
  S : Word
  deriving DecidableEq, Repr

def eval (x : Sym) (k : Nat) : Word := x.P ++ rep x.U k ++ x.S

def pad : Word := [0,0,0,0]

def symbolicSweep (tr : Trans) : Nat → Sym → Option (Sym × Nat × Nat)
  | 0,_ => none
  | fuel+1,x => do
    let (p,a,ca) ← feed tr 0 (pad++x.P)
    let (q,v,cv) ← feed tr p x.U
    if q=p then
      let (z,b,cb) ← feed tr q (x.S++pad)
      if z=1 && v.contains 1 && !v.contains 2 then
        pure (⟨b.reverse.dropWhile (·==0),v.reverse,(a.dropWhile (·==0)).reverse⟩,ca+cb,cv)
      else none
    else
      match x.U,x.S with
      | u::us,s::ss => if u=s then symbolicSweep tr fuel ⟨x.P++[s],us++[u],ss⟩ else none
      | _,_ => none

def seed : Sym := ⟨[1,2,1,1,0,0,1,0,0] ++ List.replicate 10 1,
    List.replicate 164 1, [0,0] ++ List.replicate 48 1 ++ [0,0,1,1,1,1]⟩

def epoch : Nat → Bool → Sym → Nat → Nat → Option (Sym × Nat × Nat)
  | 0,_,x,a,b => some (x,a,b)
  | n+1,back,x,a,b => do
    let (y,c,d) ← symbolicSweep (if back then transT else transC) (x.S.length+1) x
    epoch n (!back) y (a+c) (b+d)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checkEpoch : Bool :=
  match epoch 240 true seed 0 0 with
  | none => false
  | some (x,a,b) => a==15608 && b==11726 && x.U==seed.U &&
      x.P++x.S==seed.P++seed.U++seed.S &&
      (x.P.reverse.dropWhile (·==1)).reverse==(seed.P.reverse.dropWhile (·==1)).reverse &&
      x.S.dropWhile (·==1)==seed.S.dropWhile (·==1)

theorem checkedEpoch : checkEpoch = true := by decide +kernel
#print axioms checkedEpoch
end BB6.Agent30R39RepeatFeed
