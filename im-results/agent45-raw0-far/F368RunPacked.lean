import F368GrammarRise
namespace F368.Grammar.RunPacked
open Rise (Out)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def foldRight : Nat → Nat → Nat
  | 0,x => x
  | r+1,x => let y := foldRight r x; y ^^^ (y >>> (2^r))

theorem foldRight_shift (r n k : Nat) :
    foldRight r (n >>> k) = foldRight r n >>> k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [foldRight,ih,Nat.shiftRight_xor_distrib,← Nat.shiftRight_add]
    rw [Nat.add_comm k (2^r)]

theorem divX_fold (r n : Nat) :
    divX n = foldRight r (n >>> 1) ^^^ divX (n >>> (2^r)) := by
  induction r generalizing n with
  | zero => rw [divX_div]; rfl
  | succ r ih =>
    rw [ih n,ih (n >>> (2^r))]
    simp only [foldRight]
    rw [← Nat.shiftRight_add, Nat.add_comm (2^r) 1,Nat.shiftRight_add,foldRight_shift]
    rw [← Nat.shiftRight_add, Nat.pow_succ, Nat.mul_two]
    simp only [foldRight_shift,Nat.shiftRight_add] <;> ac_rfl

def fastDiv (n : Nat) : Option Nat :=
  if n >>> 1024 = 0 then some (foldRight 10 (n >>> 1)) else none

theorem fastDiv_sound {n q : Nat} (h : fastDiv n = some q) : divX n = q := by
  unfold fastDiv at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    rw [divX_fold 10 n]
    change foldRight 10 (n >>> 1) ^^^ divX (n >>> 1024) = q
    rw [hs,divX_zero,Nat.xor_zero,h]
  · contradiction

theorem phase_low (n : Nat) : polyPhase n = !(n.testBit 0 ^^ (divX n).testBit 0) := by
  have h := congrArg (fun x => x.testBit 0) (mulX_divX n)
  simp [mulX,Nat.testBit_xor,Nat.testBit_shiftLeft] at h
  unfold polyPhase
  cases hn : n.testBit 0 <;> cases hq : (divX n).testBit 0 <;> cases hp : polyParity n <;> simp_all

theorem divX_clean (n : Nat) : divX ((n <<< 1) ^^^ 1) = n ^^^ divX n := by
  rw [divX_xor,divX_shift,show divX 1 = 0 by rw [divX_div,show 1/2=0 by decide,divX_zero];rfl,Nat.xor_zero]

theorem polyWord_prependV (w : List Bool) :
    polyWord (true::w) = polyWord w ^^^ (1 <<< (w.length+1)) := by
  change polyValue 3 w = polyValue 1 w ^^^ (1 <<< (w.length+1))
  rw [polyValue_affine 3,polyValue_affine 1]
  rw [show 3 = 1 ^^^ 2 by decide,Nat.shiftLeft_xor_distrib,show 2 = 1 <<< 1 by decide,← Nat.shiftLeft_add,Nat.add_comm 1 w.length]
  ac_rfl

theorem complementXor_length (p : Bool) (w : List Bool) :
    (complementXor p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => simp [complementXor,ih]

theorem pending_length (p : Bool) : (pending p).length = p.toNat := by cases p <;> rfl

theorem scan_length (p : Bool) (w : List Bool) :
    (blockScan p w).out.length = w.length+p.toNat-(blockScan p w).phase.toNat := by
  have h := congrArg List.length (blockScan_linear p w)
  simp only [List.length_append,pending_length,complementXor_length] at h
  omega

structure Reg where
  len : Nat
  code : Nat
  deriving DecidableEq, Repr

def Reg.empty : Reg := ⟨0,1⟩
def Reg.U (n : Nat) : Reg := ⟨n,1 <<< n⟩
def Reg.V (n : Nat) : Reg := ⟨n,(1 <<< (n+1))-1⟩
def Reg.append (a b : Reg) : Reg := ⟨a.len+b.len,(a.code <<< b.len) ^^^ (b.code ^^^ (1 <<< b.len))⟩
def Reg.rel (r : Reg) (w : List Bool) : Prop := r.len=w.length ∧ r.code=polyWord w

theorem Reg.empty_rel : Reg.empty.rel [] := by exact ⟨rfl,rfl⟩

theorem Reg.append_rel {a b : Reg} {u v : List Bool} (ha : a.rel u) (hb : b.rel v) :
    (a.append b).rel (u++v) := by
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  simp only [Reg.rel,Reg.append,ha1,ha2,hb1,hb2,List.length_append,polyWord_append]
  constructor
  · trivial
  · unfold polyWord
    rw [polyValue_affine 1 v]
    rw [Nat.xor_comm (1 <<< v.length),xor_cancel_right]

def Reg.ofBool (b : Bool) : Reg := if b then Reg.V 1 else Reg.U 1

theorem Reg.ofBool_rel (b : Bool) : (Reg.ofBool b).rel [b] := by cases b <;> exact ⟨rfl,rfl⟩

theorem Reg.U_rel (n : Nat) : (Reg.U n).rel (List.replicate n false) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := Reg.append_rel (Reg.ofBool_rel false) ih
    rw [List.singleton_append] at h
    change (Reg.U 1 |>.append (Reg.U n)).rel (false::List.replicate n false) at h
    have he : (Reg.U 1).append (Reg.U n) = Reg.U (n+1) := by
      simp only [Reg.U,Reg.append,Nat.xor_self,Nat.xor_zero]
      rw [← Nat.shiftLeft_add,Nat.add_comm 1 n]
    rw [he] at h
    simpa [List.replicate_succ] using h

theorem polyWord_replicateV (n : Nat) : polyWord (List.replicate n true) = (1 <<< (n+1))-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',polyWord_append,ih]
    change (((1 <<< (n+1))-1) <<< 1) ^^^ 1 = (1 <<< (n+1+1))-1
    have hx (x : Nat) : (x <<< 1) ^^^ 1 = (x <<< 1)+1 := by
      rw [Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^1)]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.testBit_xor,Nat.testBit_or]
        have h : (1:Nat).testBit (i+1)=false := by rw [Nat.testBit_succ]; simp
        rw [h]; simp
    rw [hx, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]
    have h := Nat.two_pow_pos (n+1)
    omega

theorem Reg.V_rel (n : Nat) : (Reg.V n).rel (List.replicate n true) := by
  exact ⟨by simp [Reg.V],(polyWord_replicateV n).symm⟩

def Reg.scan (p : Bool) (r : Reg) : Option (Bool × Reg) := do
  let n := if p then r.code ^^^ (1 <<< (r.len+1)) else r.code
  let q ← fastDiv n
  let phase := !(n.testBit 0 ^^ q.testBit 0)
  return (phase,⟨r.len+p.toNat-phase.toNat,if phase then q else n ^^^ q⟩)

theorem Reg.scan_rel {p : Bool} {r : Reg} {w : List Bool} {q : Bool} {s : Reg}
    (hr : r.rel w) (h : r.scan p = some (q,s)) :
    q = (blockScan p w).phase ∧ s.rel (blockScan p w).out := by
  obtain ⟨hlen,hcode⟩ := hr
  let v := if p then true::w else w
  have hn : (if p then r.code ^^^ (1 <<< (r.len+1)) else r.code) = polyWord v := by
    cases p <;> simp [v,hlen,hcode,polyWord_prependV]
  have hscan : blockScan false v = blockScan p w := by
    cases p <;> simp [v,blockScan,blockOne]
  unfold Reg.scan at h
  rw [hn] at h
  cases hd : fastDiv (polyWord v) with
  | none => simp [hd] at h
  | some d =>
    have he := fastDiv_sound hd
    simp only [hd,bind,Option.bind_some,pure,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨hq,hs⟩ := h
    have hphase : (!( (polyWord v).testBit 0 ^^ d.testBit 0)) = (blockScan p w).phase := by
      rw [← he,← phase_low,polyPhase_word,hscan]
    rw [hq] at hphase
    refine ⟨hphase,?_⟩
    rw [← hs]
    constructor
    · simp only [hlen,scan_length,hq,hphase]
    · have hdiv := divX_blockScan v
      rw [polyNumerator,polyPhase_word,hscan,← hphase] at hdiv
      rw [hq]
      cases hq' : q <;> simp [hq',he,divX_clean] at hdiv ⊢
      all_goals assumption

#print axioms Reg.scan_rel
end F368.Grammar.RunPacked
