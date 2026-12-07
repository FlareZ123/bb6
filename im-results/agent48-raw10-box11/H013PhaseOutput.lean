import H013WordSeed

namespace H013Separator
open H013Dyadic

/-- Little-endian binary digits of an arbitrary signed integer.
The finite word depends only on the integer's residue modulo 2^n. -/
def signedBits (s : Int) : Nat → List ExtendedToken
  | 0 => []
  | n+1 => (if s%2=0 then .first else .second)::signedBits (s/2) n

def OutputShadow.signedSize (a : OutputShadow) : Int := (a.error+1)/2

theorem signedBits_nat (s n : Nat) :
    signedBits (s:Int) n=aExceptionBits s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [signedBits,aExceptionBits]
    have hm : (s:Int)%2=(s%2:Nat) := by omega
    have hd : (s:Int)/2=(s/2:Nat) := by omega
    rw [hd,ih]
    by_cases h : s%2=0
    · have h' : (s:Int)%2=0 := by omega
      simp [h,h']
    · have h' : (s:Int)%2≠0 := by omega
      simp [h,h']

theorem outputStep_f_first (a : OutputShadow) :
    outputStep (.stable .f) .first a=
      ⟨(if a.signedSize%2=0 then .first else .second)::a.tokens,
        a.growth,a.signedSize-1⟩ := by
  unfold OutputShadow.signedSize
  by_cases h : ((a.error+1)/2)%2=0
  · have hn : ((a.error+1)/2-1)%2≠0 := by omega
    simp [outputStep,ExactControl.mainOp,MainOp.output,OutputShadow.pushToken,
      needStairOne,pushStair,Stair.addOffset,Stair.maxInput,h,hn]
    omega
  · have hn : ((a.error+1)/2-1)%2=0 := by omega
    simp [outputStep,ExactControl.mainOp,MainOp.output,OutputShadow.pushToken,
      needStairOne,pushStair,Stair.addOffset,Stair.maxInput,h,hn]
    omega

theorem outputStep_f_second (a : OutputShadow) :
    outputStep (.stable .f) .second a=
      ⟨(if (a.signedSize+1)%2=0 then .first else .second)::a.tokens,
        a.growth,a.signedSize⟩ := by
  unfold OutputShadow.signedSize
  by_cases h : ((a.error+1)/2)%2=0
  · have hn : (((a.error+1)/2)+1)%2≠0 := by omega
    simp [outputStep,ExactControl.mainOp,MainOp.output,OutputShadow.pushToken,
      needStairOne,pushStair,Stair.addOffset,Stair.maxInput,h,hn]
  · have hn : (((a.error+1)/2)+1)%2=0 := by omega
    simp [outputStep,ExactControl.mainOp,MainOp.output,OutputShadow.pushToken,
      needStairOne,pushStair,Stair.addOffset,Stair.maxInput,h,hn]

theorem outputFinish_f_binary (s n : Nat) (a : OutputShadow) (hfit : s<2^n) :
    let p:=outputFinish (.stable .f) (aExceptionBits s n) a
    p.1=.stable .f ∧
    p.2.tokens=(signedBits (a.signedSize+s) n).reverse++a.tokens ∧
    p.2.growth=a.growth ∧
    p.2.signedSize=(a.signedSize+s)/2^n := by
  induction n generalizing s a with
  | zero =>
    have h : s=0 := by simp at hfit; omega
    subst s
    simp [aExceptionBits,outputFinish_nil,signedBits]
  | succ n ih =>
    have hqfit : s/2<2^n := by rw [Nat.pow_succ] at hfit; omega
    by_cases h : s%2=0
    · simp only [aExceptionBits,h,if_pos,outputFinish_step,exactStep]
      rw [outputStep_f_first]
      let b : OutputShadow := ⟨(if a.signedSize%2=0 then .first else .second)::a.tokens,a.growth,a.signedSize-1⟩
      change let p:=outputFinish (.stable .f) (aExceptionBits (s/2) n) b
        p.1=.stable .f ∧ p.2.tokens=(signedBits (a.signedSize+s) (n+1)).reverse++a.tokens ∧
        p.2.growth=a.growth ∧ p.2.signedSize=(a.signedSize+s)/2^(n+1)
      obtain ⟨hq,ht,hg,hs⟩:=ih (s/2) b hqfit
      have hb : b.signedSize=a.signedSize/2 := by simp [b,OutputShadow.signedSize]
      have hpar : (a.signedSize+s)%2=a.signedSize%2 := by omega
      have hd : (a.signedSize+s)/2=a.signedSize/2+(s/2:Nat) := by omega
      refine ⟨hq,?_,hg,?_⟩
      · rw [ht,signedBits,hpar,List.reverse_cons,hb,hd,List.append_assoc]; rfl
      · rw [hs,hb,Int.pow_succ,Int.mul_comm (2^n) 2,
          ← Int.ediv_ediv_of_nonneg (by decide : (0:Int)≤2),hd]
    · simp only [aExceptionBits,h,ite_false,outputFinish_step,exactStep]
      rw [outputStep_f_second]
      let b : OutputShadow := ⟨(if (a.signedSize+1)%2=0 then .first else .second)::a.tokens,a.growth,a.signedSize⟩
      change let p:=outputFinish (.stable .f) (aExceptionBits (s/2) n) b
        p.1=.stable .f ∧ p.2.tokens=(signedBits (a.signedSize+s) (n+1)).reverse++a.tokens ∧
        p.2.growth=a.growth ∧ p.2.signedSize=(a.signedSize+s)/2^(n+1)
      obtain ⟨hq,ht,hg,hs⟩:=ih (s/2) b hqfit
      have hb : b.signedSize=(a.signedSize+1)/2 := rfl
      have hpar : (a.signedSize+s)%2=(a.signedSize+1)%2 := by omega
      have hd : (a.signedSize+s)/2=(a.signedSize+1)/2+(s/2:Nat) := by omega
      refine ⟨hq,?_,hg,?_⟩
      · rw [ht,signedBits,hpar,List.reverse_cons,hb,hd,List.append_assoc]; rfl
      · rw [hs,hb,Int.pow_succ,Int.mul_comm (2^n) 2,
          ← Int.ediv_ediv_of_nonneg (by decide : (0:Int)≤2),hd]

/-- Adding the binary digit at position n leaves all lower digits
unchanged and complements the quotient parity. -/
theorem signedBits_add_pow (s : Int) (n : Nat) :
    signedBits (s+2^n) (n+1)=
      signedBits s n++[if (s/2^n)%2=0 then .second else .first] := by
  induction n generalizing s with
  | zero =>
    simp [signedBits]
    by_cases h : s%2=0
    · have h' : (s+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (s+1)%2=0 := by omega
      simp [h,h']
  | succ n ih =>
    rw [Int.pow_succ]
    have hpar : (s+2^n*2)%2=s%2 := by omega
    have hd : (s+2^n*2)/2=s/2+2^n := by
      exact Int.add_mul_ediv_right s (2^n) (by decide)
    rw [signedBits, hpar, hd]
    conv => rhs; rw [signedBits,List.cons_append]
    rw [ih]
    rw [Int.mul_comm (2^n) 2,← Int.ediv_ediv_of_nonneg (by decide : (0:Int)≤2)]

theorem outputClose_f (a : OutputShadow) :
    outputClose (.stable .f) a=
      some ⟨(if a.signedSize%2=0 then .second else .first)::a.tokens,
        a.growth,(a.signedSize+1)/2⟩ := by
  simp [outputClose,ExactControl.project,ControlView.closeStair,MainOp.output,
    OutputShadow.pushToken,OutputShadow.signedSize,Stair.maxInput]
  constructor
  · rfl
  · omega

/-- Exact phase transition after an arbitrary F entry, including
the mandatory close. In particular the *new* binary tail is given
by low bits of Z=oldPhase+signedSize+2^n; the new signed size error
is the quotient by 2^(n+1). -/
theorem outputFinish_close_f_binary (s n : Nat) (a : OutputShadow)
    (hfit : s<2^n) :
    let p:=outputFinish (.stable .f) (aExceptionBits s n) a
    outputClose p.1 p.2=
      some ⟨(signedBits (a.signedSize+s+2^n) (n+1)).reverse++a.tokens,
        a.growth,(a.signedSize+s+2^n)/2^(n+1)⟩ := by
  obtain ⟨hq,ht,hg,hs⟩:=outputFinish_f_binary s n a hfit
  dsimp only
  rw [hq,outputClose_f,ht,hg,hs,signedBits_add_pow,List.reverse_append]
  congr 2
  rw [Int.pow_succ,← Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide : (0:Int)<2)))]
  have H := Int.add_mul_ediv_right (a.signedSize+s) 1 (c:=2^n)
    (Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<2)))
  simpa using congrArg (fun x : Int=>x/2) H.symm

/-- A nonnegative phase above the incoming deficit puts the next
binary tail in the upper half and ensures exact zero-error saturation. -/
theorem outputFinish_close_f_positivePhase (s n : Nat) (a : OutputShadow)
    (hs : s<2^n) (hz : 0≤a.signedSize+s) (hy : a.signedSize≤0) :
    ∃ z : OutputShadow,
      outputClose (outputFinish (.stable .f) (aExceptionBits s n) a).1
        (outputFinish (.stable .f) (aExceptionBits s n) a).2=some z ∧
      z.error=0 ∧ z.growth=a.growth ∧
      z.tokens=(aExceptionBits (a.signedSize+s+2^n).toNat (n+1)).reverse++a.tokens ∧
      2^n≤(a.signedSize+s+2^n).toNat ∧
      (a.signedSize+s+2^n).toNat<2^(n+1) := by
  have H := outputFinish_close_f_binary s n a hs
  have hb : (s:Int)<2^n := by exact_mod_cast hs
  have hp : (0:Int)<2^n := Int.pow_pos (by decide)
  have hlo : (2:Int)^n≤a.signedSize+s+2^n := by omega
  have hhi : a.signedSize+s+2^n<2^(n+1) := by rw [Int.pow_succ]; omega
  have hnon : 0≤a.signedSize+s+2^n := by omega
  have hquot : (a.signedSize+s+2^n)/2^(n+1)=0 := by
    exact Int.ediv_eq_zero_of_lt hnon hhi
  rw [hquot] at H
  refine ⟨_,H,rfl,rfl,?_,?_,?_⟩
  · rw [← signedBits_nat,Int.toNat_of_nonneg hnon]
  · exact_mod_cast (show ((2^n:Nat):Int)≤((a.signedSize+s+2^n).toNat:Int) by
      rw [Int.toNat_of_nonneg hnon]; simpa using hlo)
  · exact_mod_cast (show ((a.signedSize+s+2^n).toNat:Int)<((2^(n+1):Nat):Int) by
      rw [Int.toNat_of_nonneg hnon]; simpa using hhi)

#print axioms outputFinish_close_f_binary
#print axioms outputFinish_close_f_positivePhase

end H013Separator
