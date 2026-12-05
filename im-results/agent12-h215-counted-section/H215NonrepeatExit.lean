import H215NestedDoubleExit
namespace H215
set_option maxHeartbeats 1000000
attribute [local irreducible] run

/-- All exits after the shrinking branch has stopped; no double-block
    constructor is allowed, so this is a genuine elimination of that phase. -/
inductive DoubleNonrepeatCut (mass : Nat) : Config → Prop
  | section {c : Config} : MarkedOutcome mass c → DoubleNonrepeatCut mass c
  | frame (b u z marker tag : Nat) (hb : 7≤b) (hz : 2≤z) (hmk : marker≤1)
      (ht : tag≤2) (hu : tag=2 → u=0)
      (hm : mass≤2*b+u+terminalSize tag+3*z+3*marker) :
      DoubleNonrepeatCut mass (payloadFrame b u z marker tag)
  | corridor (b u v z tag : Nat) (hb : 7≤b) (hv : 8≤v) (hz : 1≤z)
      (ht : tag≤2) (hu : tag=2 → u=0)
      (hm : mass≤2*b+u+2*v+3*z+terminalSize tag) :
      DoubleNonrepeatCut mass (corridorPayload b u v z tag)

theorem double_two_odd_exit (k q b u rho tag : Nat) (hk : 7≤k) (hb : 10≤b) (hpar : k%2=0)
    (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0) :
  ∃ n c, 0<n ∧ run n (doubleSection k (3*q+2) b u rho tag)=some c ∧
    DoubleNonrepeatCut (2*k+3*q+3+2*b+u+terminalSize tag+3*rho) c := by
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
  have hkd : k-1=2*d+1 := by dsimp [d]; omega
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


theorem double_nonrepeat_reduce (k j b u rho tag : Nat) (hk : 7≤k) (hb : 10≤b)
    (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0)
    (hnot : k%2≠1 ∨ j%3≠2) :
  ∃ n c, 0<n ∧ run n (doubleSection k j b u rho tag)=some c ∧
    DoubleNonrepeatCut (2*k+j+2*b+u+terminalSize tag+3*rho+1) c := by
  let q := j/3
  have hc : j=3*q ∨ j=3*q+1 ∨ j=3*q+2 := by dsimp [q]; omega
  rcases hc with h0|h1|h2
  · rw [h0]
    obtain ⟨n,c,hn,he,ho⟩ := double_zero_total k q b u rho tag (by omega) hrho htag hu (by omega)
    exact ⟨n,c,hn,he,.section ho⟩
  · rw [h1]
    have he := double_one_corridor k q b u rho tag (by omega) hrho
    exact ⟨_,_,by omega,he,.corridor (b-1) u (k+2*rho+1) (q+1) tag (by omega) (by omega) (by omega) htag hu (by omega)⟩
  · have hpar : k%2=0 := by omega
    rw [h2]
    obtain ⟨n,c,hn,he,ho⟩ := double_two_odd_exit k q b u rho tag hk hb hpar hrho htag hu
    have heq : 2*k+(3*q+2)+2*b+u+terminalSize tag+3*rho+1=2*k+3*q+3+2*b+u+terminalSize tag+3*rho := by omega
    rw [heq]
    exact ⟨n,c,hn,he,ho⟩

/-- A complete exit of the large balanced even nested-defect subphase.
    It cannot return to a double block. The remaining corridor/frame
    obligations are represented explicitly. -/
theorem critical_balanced_even_nonrepeat (k q rho t a eps : Nat)
    (hrho : rho≤1) (hkr : k+2*rho=2+2*t)
    (hj : 3*q+1≤k) (hq : q=2*a+1+eps)
    (he : eps≤1) (ha : a%2=0) (ha' : 4≤a) :
    ∃ n c mass, 0<n ∧ 35≤mass ∧ run n (pairSection k (3*q+1) rho 1)=some c ∧
      DoubleNonrepeatCut mass c := by
  obtain ⟨n,s,hn,h₁,hk,hb,hj',hr',hout⟩ := critical_balanced_even_chain_exit k q rho t a eps hrho hkr hj hq he ha ha'
  obtain ⟨m,c,hm,h₂,ho⟩ := double_nonrepeat_reduce s.k s.j s.b (3*t+1) s.rho 0 hk hb hr' (by omega) (by omega) hout
  exact ⟨n+m,c,_,by omega,by omega,chain h₁ h₂,ho⟩

#print axioms double_two_odd_exit
#print axioms double_nonrepeat_reduce
#print axioms critical_balanced_even_nonrepeat
end H215
