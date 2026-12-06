import H013EpochSignature

namespace H013Separator
open Mode

/-- Each F recovery token writes one new eventual-exception token.
Existing signature entries never change during ordinary service. -/
def fRecoverySignature : List ExtendedToken → Nat → List ExtendedToken
  | [],_ => []
  | .counter n::ts,s => .counter n::fRecoverySignature ts (2^n*s)
  | .sealed n::ts,s => .sealed n::fRecoverySignature ts (2^n*s)
  | .pass::ts,s => .pass::fRecoverySignature ts s
  | .first::ts,s => (if s%2=0 then .first else .second)::fRecoverySignature ts (s/2)
  | .second::ts,s => (if s%2=0 then .second else .first)::fRecoverySignature ts ((s+1)/2)

theorem F_recover_signature (ts : List ExtendedToken) (frames : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : 0<fRecoverySize ts (extendedSize frames bs)) :
    ∃ frames' cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize frames' cs=fRecoverySize ts (extendedSize frames bs) ∧
      exceptionSignature frames' cs=exceptionSignature frames bs++fRecoverySignature ts (extendedSize frames bs) ∧
      Feed K ⟨F,extendedWord frames (1::(bitsL bs++T)),[]⟩
        (ts.map ExtendedToken.word).flatten
        ⟨F,extendedWord frames' (1::(bitsL cs++T)),[]⟩ := by
  induction ts generalizing frames bs with
  | nil => exact ⟨frames,bs,0,rfl,rfl,rfl,by simp [fRecoverySignature],.nil _⟩
  | cons tok rest ih =>
    let L := extendedWord frames (1::(bitsL bs++T))
    have hg : GoodWord L := extended_good frames
      (good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT))
    cases tok with
    | counter n =>
      let fs := ExtendedFrame.counter (List.replicate n false)::frames
      have hs := extendedSize_counter (List.replicate n false) frames bs
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hsig,hpath⟩ := ih fs bs hf
      have h := F_token_counter n L hg
      refine ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        ?_,by simpa [fs,L,extendedWord] using h.append hpath⟩
      simp [hsig,fs,exceptionSignature,fRecoverySignature,List.append_assoc,hs]
    | sealed n =>
      let fs := ExtendedFrame.sealed (List.replicate n false)::frames
      have hs := extendedSize_sealed (List.replicate n false) frames bs
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hsig,hpath⟩ := ih fs bs hf
      have h := F_token_sealed n L hg
      refine ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        ?_,by simpa [fs,L,extendedWord] using h.append hpath⟩
      simp [hsig,fs,exceptionSignature,fRecoverySignature,List.append_assoc,hs]
    | second =>
      let fs := ExtendedFrame.double::frames
      have hs := extendedSize_double frames bs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hsig,hpath⟩ := ih fs bs hf
      have h := F_token_second L hg
      refine ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        ?_,by simpa [fs,L,extendedWord] using h.append hpath⟩
      simp [hsig,fs,exceptionSignature,fRecoverySignature,List.append_assoc,hs]
    | pass =>
      let fs := ExtendedFrame.pass::frames
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,extendedSize_pass,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hsig,hpath⟩ := ih fs bs hf
      have h := F_token_pass L hg
      refine ⟨fs',cs,_,hl,hv,by simpa [fs,extendedSize_pass,fRecoverySize] using hcap,
        ?_,by simpa [fs,L,extendedWord] using h.append hpath⟩
      simp [hsig,fs,exceptionSignature,fRecoverySignature,List.append_assoc,extendedSize_pass]
    | first =>
      have hsize : 2≤extendedSize frames bs := by
        by_cases h : 2≤extendedSize frames bs
        · exact h
        · have h0 : extendedSize frames bs/2=0 := by omega
          simp [fRecoverySize,h0,fRecoverySize_zero] at hfit
      have hsafe : bval bs+2*extendedDemand frames 1<2^bs.length :=
        (extendedSafeLimit_iff frames bs 1).2 (by unfold extendedSize at hsize; omega)
      obtain ⟨us,ds,k,hu,hl,hv,hk,hiter⟩ := extended_binary_range frames 1 bs T hT hsafe
      have h := F_pair_prepend hiter.one hg
      have hc := hu.capacity_sub hl hv
      let fs := ExtendedFrame.double::us
      have hs : extendedSize fs ds=extendedSize frames bs/2 := by
        rw [show fs=ExtendedFrame.double::us from rfl,extendedSize_double]
        unfold extendedSize
        omega
      have hf : 0<fRecoverySize rest (extendedSize fs ds) := by
        simpa [hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl',hv',hcap,hsig,hpath⟩ := ih fs ds hf
      refine ⟨fs',cs,_,by omega,by omega,by simpa [hs,fRecoverySize] using hcap,
        ?_,by simpa [fs,L,extendedWord,ExtendedToken.word] using h.append hpath⟩
      have hsig0 := hu.exceptionSignature_eq hl hv
      have hcap0 : extendedSize us ds+1=extendedSize frames bs := by
        unfold extendedSize
        omega
      by_cases hp : extendedSize frames bs%2=0
      · have hp' : ¬ extendedSize us ds%2=0 := by omega
        simp [hsig,fs,exceptionSignature,hsig0,hs,fRecoverySignature,hp,hp',List.append_assoc]
      · have hp' : extendedSize us ds%2=0 := by omega
        simp [hsig,fs,exceptionSignature,hsig0,hs,fRecoverySignature,hp,hp',List.append_assoc]



#print axioms F_recover_signature
end H013Separator
