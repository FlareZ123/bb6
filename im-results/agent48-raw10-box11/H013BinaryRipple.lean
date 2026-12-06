import H013FSignature

namespace H013Separator
open Mode

/-- Boolean encoding of a run of doubler tokens, inner first. -/
def dTokens (bs : List Bool) : List ExtendedToken :=
  bs.map (fun b => if b then .second else .first)

theorem dRecoverySize (bs : List Bool) (s : Nat) :
    fRecoverySize (dTokens bs) s=(s+bval bs)/2^bs.length := by
  induction bs generalizing s with
  | nil => simp [dTokens,fRecoverySize,bval]
  | cons b bs ih =>
    cases b <;> simp only [dTokens,List.map_cons,Bool.false_eq_true,if_false,if_true,
      fRecoverySize,bval,Bool.toNat_false,Bool.toNat_true,List.length_cons,Nat.pow_succ]
    · have h := ih (s/2)
      change fRecoverySize (dTokens bs) (s/2)=(s+(0+2*bval bs))/(2^bs.length*2)
      rw [h,Nat.mul_comm (2^bs.length) 2,← Nat.div_div_eq_div_mul]
      congr 1
      omega
    · have h := ih ((s+1)/2)
      change fRecoverySize (dTokens bs) ((s+1)/2)=(s+(1+2*bval bs))/(2^bs.length*2)
      rw [h,Nat.mul_comm (2^bs.length) 2,← Nat.div_div_eq_div_mul]
      congr 1
      omega

theorem dRecoverySignature (bs : List Bool) (s : Nat) :
    fRecoverySignature (dTokens bs) s=aExceptionBits (s+bval bs) bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [dTokens,List.map_cons,Bool.false_eq_true,if_false,if_true,
      fRecoverySignature,bval,Bool.toNat_false,Bool.toNat_true,List.length_cons,aExceptionBits]
    · change (if s%2=0 then .first else .second)::fRecoverySignature (dTokens bs) (s/2)=_
      rw [ih]
      have hp : (s+2*bval bs)%2=s%2 := by omega
      have hd : (s+2*bval bs)/2=s/2+bval bs := by omega
      simp [hp,hd]
    · change (if s%2=0 then .second else .first)::fRecoverySignature (dTokens bs) ((s+1)/2)=_
      rw [ih]
      have hd : (s+(1+2*bval bs))/2=(s+1)/2+bval bs := by omega
      rw [hd]
      by_cases hp : s%2=0
      · have hp' : ¬ (s+(1+2*bval bs))%2=0 := by omega
        simp [hp,hp']
      · have hp' : (s+(1+2*bval bs))%2=0 := by omega
        simp [hp,hp']

/-- The actual F recovery of a doubler-only suffix is a binary ripple:
the retained output digits are low bits of s+v, and the final exact
capacity is the high part. The positive quotient is the only guard. -/
theorem F_recover_binary_ripple (ds : List Bool) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hfit : 2^ds.length≤extendedSize fs bs+bval ds) :
    ∃ gs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize gs cs=(extendedSize fs bs+bval ds)/2^ds.length ∧
      exceptionSignature gs cs=exceptionSignature fs bs++
        aExceptionBits (extendedSize fs bs+bval ds) ds.length ∧
      Feed K ⟨F,extendedWord fs (1::(bitsL bs++T)),[]⟩
        ((dTokens ds).map ExtendedToken.word).flatten
        ⟨F,extendedWord gs (1::(bitsL cs++T)),[]⟩ := by
  have hp : 0<fRecoverySize (dTokens ds) (extendedSize fs bs) := by
    rw [dRecoverySize]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by simpa using hfit)
  obtain ⟨gs,cs,K,hl,hv,hsize,hsig,hfeed⟩ :=
    F_recover_signature (dTokens ds) fs bs T hT hp
  exact ⟨gs,cs,K,hl,hv,by simpa [dRecoverySize] using hsize,
    by simpa [dRecoverySignature] using hsig,hfeed⟩

#print axioms dRecoverySize
#print axioms dRecoverySignature
#print axioms F_recover_binary_ripple
end H013Separator
