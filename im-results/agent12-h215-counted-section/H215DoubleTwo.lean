import H215Payload
namespace H215
set_option maxHeartbeats 1000000
attribute [local irreducible] run

/-- The two-one separator creates a defect while retaining the complete
    terminal payload. Both left parity classes and right flags are covered. -/
theorem double_two_reduce (k q b u rho tag : Nat) (hk : 7≤k) (hb : 8≤b)
    (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0) :
  ∃ n c, 0<n ∧ run n (doubleSection k (3*q+2) b u rho tag)=some c ∧
    PayloadCut (2*k+3*q+3+2*b+u+terminalSize tag+3*rho) c := by
  let l := P (b-1) (Ones u (terminalTail tag))
  have hl : Ones 2 (P b (Ones u (terminalTail tag)))=pre [true,true,false] (Ones 1 l) := by
    dsimp [l]
    rw [show b=b-1+1 by omega]
    rfl
  have h₁ := terminal_drain_uniform k q rho hrho (Ones 2 (P b (Ones u (terminalTail tag))))
  have he : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (doubleSection k (3*q+2) b u rho tag)=
      some (B1 (P k (pre [true,true,false] (Ones 1 l))) (scanRight q rho)) := by
    unfold doubleSection
    have hsplit : Ones (3*q+2) (P b (Ones u (terminalTail tag)))=J q (Ones 2 (P b (Ones u (terminalTail tag)))) := by
      rw [j_ones]
      exact (rep_add [true] (3*q) 2 (P b (Ones u (terminalTail tag)))).symm
    rw [hsplit,hl]
    rw [hl] at h₁
    exact h₁
  have h₂ := scan_two k q rho (by omega) (Ones 1 l)
  have h₀ := chain he h₂
  let d := (k-1)/2
  by_cases hp : (k-1)%2=0
  · have hkd : k-1=2*d := by dsimp [d]; omega
    have hd : 3≤d := by omega
    let a := (d+q+1+rho)/2
    let r := (d+q+1+rho)%2
    have ha : d+(q+1)+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h₃ := even_defect_uniform d (q+1) 1 rho a r hd hrho ha l
    rw [←hkd] at h₃
    have hh : 0<evenDefectClock d rho a := by unfold evenDefectClock; split <;> omega
    refine ⟨_,_,by omega,chain h₀ h₃,.double (3*a+3) (d-3+rho+1) (b-1) u r tag (by omega) (by omega) hr htag hu ?_⟩
    omega
  · have hkd : k-1=2*d+1 := by dsimp [d]; omega
    let e := (d+3+rho)/3
    let s := (d+3+rho)%3
    let z := e+d+q+3+rho
    have hes : d+2+1+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : z=e+d+(q+1)+2+rho := by dsimp [z]; omega
    have h₃ := odd_defect_uniform d (q+1) 1 rho e s hrho hes l
    rw [←hkd,←hz] at h₃
    have hh : 0<oddDefectClock d rho e := by unfold oddDefectClock; split <;> omega
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h0|h1|h2
    · rw [h0] at h₃
      have h₄ := c0_nonterminal_zero (b-3) (Ones u (terminalTail tag)) (Z z blank)
      rw [show b-3+2=b-1 by omega] at h₄
      refine ⟨_,_,by omega,chain (chain h₀ h₃) h₄,.frame (b-3) u z 1 tag (by omega) (by omega) (by omega) htag hu ?_⟩
      omega
    · rw [h1] at h₃
      have h₄ := c0_nonterminal_one (b-1) (Ones u (terminalTail tag)) (Z z blank)
      refine ⟨_,_,by omega,chain (chain h₀ h₃) h₄,.frame (b-1) u z 0 tag (by omega) (by omega) (by omega) htag hu ?_⟩
      omega
    · rw [h2] at h₃
      have h₄ := c0_nonterminal_two (b-2) (Ones u (terminalTail tag)) (Z z blank)
      rw [show b-2+1=b-1 by omega] at h₄
      refine ⟨_,_,by omega,chain (chain h₀ h₃) h₄,.frame (b-2) u z 1 tag (by omega) (by omega) (by omega) htag hu ?_⟩
      omega

theorem lift_double_two_reduce {c : BB6Coverage.Config} (k q b u rho tag : Nat) (hk : 7≤k) (hb : 8≤b)
    (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0)
    (hc : relative c=doubleSection k (3*q+2) b u rho tag) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧
    PayloadCut (2*k+3*q+3+2*b+u+terminalSize tag+3*rho) (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := double_two_reduce k q b u rho tag hk hb hrho htag hu
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

#print axioms double_two_reduce
#print axioms lift_double_two_reduce
end H215
