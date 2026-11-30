import D0LongCarry
namespace BB6.Agent14Holdout11

/-- General carry blocks: a zero/two carry may contain any number of
    intermediate zero-residue runs. All gap lengths are two. -/
inductive LongCarryBlock where
  | ordinary (k : Nat)
  | zeroChainTwo (i : Nat) (zs : List Nat) (j : Nat)

def longWord : List LongCarryBlock → Nat → Nat
  | [],s => s
  | .ordinary j::cs,s => pre (6*j+2) (4*longWord cs s)
  | .zeroChainTwo i zs j::cs,s => longZeroTwoWord i zs j (longWord cs s)

def longCost : List LongCarryBlock → Nat
  | [] => 0
  | .ordinary j::cs => 34*j+72+longCost cs
  | .zeroChainTwo i zs j::cs => zeroCost zs+34*i+34*j+178+longCost cs

def longOut : List LongCarryBlock → Nat → Nat
  | [],x => x
  | .ordinary j::cs,x => push111100 j (16*longOut cs x+15)
  | .zeroChainTwo i zs j::cs,x => longZeroTwoOut i zs j (longOut cs x)

def longEndCost : List LongCarryBlock → Nat
  | [] => 0
  | .ordinary j::cs => 34*j+34+longEndCost cs
  | .zeroChainTwo i zs j::cs => zeroCost zs+34*i+34*j+140+longEndCost cs

def longEndOut : List LongCarryBlock → Nat → Nat
  | [],x => x
  | .ordinary j::cs,x => flushOut j (longEndOut cs x)
  | .zeroChainTwo i zs j::cs,x => longZeroTwoEndOut i zs j (longEndOut cs x)

theorem longWord_positive (cs : List LongCarryBlock) (s : Nat)
    (hs : ∃ a,s=pre 1 a) : ∃ a,longWord cs s=pre 1 a := by
  cases cs with
  | nil => simpa [longWord] using hs
  | cons h cs =>
    cases h with
    | ordinary j => exact ⟨pre (6*j+1) (4*longWord cs s),by simp only [longWord]; rw [←pre_add]; congr 1; omega⟩
    | zeroChainTwo i zs j =>
      exact ⟨pre (6*i+5) (4*zeroWord zs (pre (6*j+8) (4*longWord cs s))),by
        simp only [longWord,longZeroTwoWord]; rw [←pre_add]; congr 1; omega⟩

/-- Unbounded alternation of ordinary carry blocks and arbitrary-length
    zero/two chains, through any uniformly resolving continuation. -/
theorem longPrefixLift (cs : List LongCarryBlock) (s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) (k l : Nat) :
    nrun (longCost cs+c) (d0 (frame k l) (pre 3 (longWord cs s))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*longOut cs x))) := by
  induction cs generalizing k l with
  | nil => simpa [longCost,longWord,longOut] using base k l
  | cons h cs ih =>
    cases h with
    | ordinary j =>
      let t := longWord cs s
      obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := longWord_positive cs s hs
      have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
      simp only [longWord,longCost,longOut,←pre_add]
      rw [show 3+(6*j+2)=6*j+5 by omega]
      change nrun (34*j+72+longCost cs+c) (d0 (frame k l) (pre (6*j+5) (4*t))) = _
      rw [ha,show 34*j+72+longCost cs+c=(14*j+16)+((longCost cs+c)+(56+20*j)) by omega,
        nrun_add,mergeRun,Option.bind_some,hb,nrun_add]
      have g := ih j (frame k l)
      change nrun (longCost cs+c) (d0 (frame j (frame k l)) (pre 3 t)) = _ at g
      rw [g,Option.bind_some,unwindFrame]
    | zeroChainTwo i zs j =>
      simp only [longWord,longCost,longOut]
      rw [show zeroCost zs+34*i+34*j+178+longCost cs+c=zeroCost zs+34*i+34*j+178+(longCost cs+c) by omega]
      exact longZeroTwoLift i zs j (longWord cs s) (longCost cs+c) (longOut cs x)
        (longWord_positive cs s hs) ih k l

/-- Unbounded alternation of those same blocks through a terminal
    continuation, retaining the exact terminal clock. -/
theorem longTerminalLift (cs : List LongCarryBlock) (s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun (c+18+20*k) (d0 (frame k l) (pre 3 s)) =
      some (d0 (zeroFrame 1 l) (2*flushOut k x))) (k l : Nat) :
    nrun (longEndCost cs+c+18+20*k) (d0 (frame k l) (pre 3 (longWord cs s))) =
      some (d0 (zeroFrame 1 l) (2*flushOut k (longEndOut cs x))) := by
  induction cs generalizing k l with
  | nil => simpa [longEndCost,longWord,longEndOut] using base k l
  | cons h cs ih =>
    cases h with
    | ordinary j =>
      let t := longWord cs s
      obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := longWord_positive cs s hs
      have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
      simp only [longWord,longEndCost,longEndOut,←pre_add]
      rw [show 3+(6*j+2)=6*j+5 by omega]
      change nrun (34*j+34+longEndCost cs+c+18+20*k) (d0 (frame k l) (pre (6*j+5) (4*t))) = _
      rw [ha,show 34*j+34+longEndCost cs+c+18+20*k=(14*j+16)+((longEndCost cs+c+18+20*j)+(18+20*k)) by omega,
        nrun_add,mergeRun,Option.bind_some,hb,nrun_add]
      have g := ih j (frame k l)
      change nrun (longEndCost cs+c+18+20*j) (d0 (frame j (frame k l)) (pre 3 t)) = _ at g
      rw [g,Option.bind_some,zeroFrame]
      exact flushFrame k l (flushOut j (longEndOut cs x))
    | zeroChainTwo i zs j =>
      simp only [longWord,longEndCost,longEndOut]
      rw [show zeroCost zs+34*i+34*j+140+longEndCost cs+c+18+20*k=zeroCost zs+34*i+34*j+140+(longEndCost cs+c)+18+20*k by omega]
      exact longZeroTwoEndLift i zs j (longWord cs s) (longEndCost cs+c) (longEndOut cs x)
        (longWord_positive cs s hs) ih k l

theorem emptyLeftLongLift (cs : List LongCarryBlock) (s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) :
    nrun (longCost cs+c+16) (d0 0 (pre 5 (4*longWord cs s))) =
      some (d0 0 (pre 7 (4*longOut cs x))) := by
  let t := longWord cs s
  obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := longWord_positive cs s hs
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  change nrun (longCost cs+c+16) (d0 0 (pre 5 (4*t))) = _
  rw [ha,show longCost cs+c+16=16+(longCost cs+c) by omega,nrun_add]
  have g := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at g
  rw [g,Option.bind_some,hb]
  have h := longPrefixLift cs s c x hs base 0 0
  simpa [t,push110] using h

theorem emptyLeftLongTerminal (cs : List LongCarryBlock) (s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun (c+18+20*k) (d0 (frame k l) (pre 3 s)) =
      some (d0 (zeroFrame 1 l) (2*flushOut k x))) :
    nrun (longEndCost cs+c+64) (d0 0 (pre 5 (4*longWord cs s))) =
      some (d0 0 (pre 13 (longEndOut cs x))) := by
  let t := longWord cs s
  obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := longWord_positive cs s hs
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  change nrun (longEndCost cs+c+64) (d0 0 (pre 5 (4*t))) = _
  rw [ha,show longEndCost cs+c+64=16+((longEndCost cs+c+18)+30) by omega,nrun_add]
  have g := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at g
  rw [g,Option.bind_some,hb,nrun_add]
  have h := longTerminalLift cs s c x hs base 0 0
  simp only [Nat.mul_zero,Nat.add_zero] at h
  change nrun (longEndCost cs+c+18) (d0 (frame 0 0) (pre 3 t)) = _ at h
  rw [h,Option.bind_some,zeroFrame,finishEnd,flushOut]
  have hf (b : Nat) : 16*b+15=pre 4 b := by simp [pre]; omega
  rw [hf,←pre_add]

/-- Explicit normal-return corollary with arbitrary zero-chain resolver. -/
theorem emptyLeftLongZeroChain (cs : List LongCarryBlock) (i : Nat) (zs : List Nat) (j b : Nat) :
    nrun (longCost cs+zeroCost zs+34*i+34*j+144)
      (d0 0 (pre 5 (4*longWord cs (zeroResolveWord i zs j b)))) =
      some (d0 0 (pre 7 (4*longOut cs (zeroResolveOut i zs j b)))) := by
  have ht : ∃ a, zeroResolveWord i zs j b=pre 1 a :=
    ⟨pre (6*i+5) (4*zeroWord zs (pre (6*j+4) (4*b))),by
      unfold zeroResolveWord; rw [←pre_add]; congr 1; omega⟩
  rw [show longCost cs+zeroCost zs+34*i+34*j+144=longCost cs+(zeroCost zs+34*i+34*j+128)+16 by omega]
  exact emptyLeftLongLift cs _ _ _ ht (fun k l => zeroChainBase i j b k l zs)

/-- Explicit terminal corollary: either terminal residue, with arbitrarily
    many long carry blocks before it. -/
theorem emptyLeftLongEnd (cs : List LongCarryBlock) (m : Nat) (z : Bool) :
    nrun (longEndCost cs+34*m+(if z then 175 else 141))
      (d0 0 (pre 5 (4*longWord cs (pre (6*m+(if z then 2 else 6)) 0)))) =
      some (d0 0 (pre 13 (longEndOut cs (4*push111100 m 15)))) := by
  let s := pre (6*m+(if z then 2 else 6)) 0
  have hs : ∃ a,s=pre 1 a := by
    refine ⟨pre (6*m+(if z then 2 else 6)-1) 0,?_⟩
    dsimp [s]; rw [←pre_add]; congr 1; cases z <;> simp <;> omega
  have base (k l : Nat) : nrun (34*m+(if z then 111 else 77)+18+20*k) (d0 (frame k l) (pre 3 s)) =
      some (d0 (zeroFrame 1 l) (2*flushOut k (4*push111100 m 15))) := by
    have g := endCarryFrom [] k l m z
    simpa [s,endCarryCost,carryWord,endCarryOut,zeroFrame] using g
  have h := emptyLeftLongTerminal cs s (34*m+(if z then 111 else 77)) (4*push111100 m 15) hs base
  dsimp [s] at h
  rw [show longEndCost cs+34*m+(if z then 175 else 141)=longEndCost cs+(34*m+(if z then 111 else 77))+64 by cases z <;> simp <;> omega]
  exact h

#print axioms longPrefixLift
#print axioms longTerminalLift
#print axioms emptyLeftLongZeroChain
#print axioms emptyLeftLongEnd
end BB6.Agent14Holdout11
