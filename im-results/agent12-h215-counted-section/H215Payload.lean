import H215TerminalScan
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] run

def doubleSection (k j b u rho tag : Nat) : Config :=
  A0 (pre [true,true] (P k (Ones j (P b (Ones u (terminalTail tag)))))) (cons true (Z rho blank))

def payloadFrame (b u z marker tag : Nat) : Config :=
  B1 (P b (Ones u (terminalTail tag))) (cons false (frameTail marker z))

/-- Blocks separated by a multiple of three ones merge without disturbing
    their final payload. The remaining triples are not discarded. -/
theorem double_zero_total (k q b u rho tag : Nat) (hb : 7≤b) (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0)
    (hm : 32≤2*k+3*q+2*b+u+terminalSize tag+3*rho) :
  ∃ n c, 0<n ∧ run n (doubleSection k (3*q) b u rho tag)=some c ∧
    MarkedOutcome (2*k+3*q+2*b+u+terminalSize tag+3*rho+1) c := by
  have h₁ := terminal_drain_uniform k q rho hrho (P b (Ones u (terminalTail tag)))
  rw [Padd] at h₁
  have h₁' : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (doubleSection k (3*q) b u rho tag)=
      some (terminalScanR (k+b) u q rho tag) := by
    unfold doubleSection
    rw [←j_ones]
    exact h₁
  obtain ⟨n,c,hn,h₂,ho⟩ := terminal_scan_residual_total (k+b) u q rho tag (by omega) hrho htag hu (by omega)
  exact ⟨_,c,by omega,chain h₁' h₂,markedOutcome_weaken (by omega) ho⟩

/-- A cut before a terminal payload: all size information is retained,
    including frames with a marker on the right. -/
inductive PayloadCut (mass : Nat) : Config → Prop
  | double (k j b u rho tag : Nat) (hk : 3≤k) (hb : 7≤b) (hr : rho≤1) (ht : tag≤2) (hu : tag=2 → u=0)
      (hm : mass≤2*k+j+2*b+u+terminalSize tag+3*rho) :
      PayloadCut mass (doubleSection k j b u rho tag)
  | frame (b u z marker tag : Nat) (hb : 5≤b) (hz : 2≤z) (hmk : marker≤1) (ht : tag≤2) (hu : tag=2 → u=0)
      (hm : mass≤2*b+u+terminalSize tag+3*z+3*marker) :
      PayloadCut mass (payloadFrame b u z marker tag)

/-- Generalizes the nested-even defect reduction to arbitrary terminal
    payloads, with strict nominal mass growth. -/
theorem defect_payload_reduce (a eps b u tag : Nat) (heps : eps≤1) (hb : 7≤b) (htag : tag≤2) (hu : tag=2 → u=0) :
  ∃ n c, 0<n ∧ run n
    (B1 (P (3*a) (ZZ (Ones (4+eps) (P b (Ones u (terminalTail tag)))))) (K (Z eps blank)))=some c ∧
    PayloadCut (6*a+7+4*eps+2*b+u+terminalSize tag) c := by
  let l := P b (Ones u (terminalTail tag))
  by_cases ha0 : a=0
  · subst a
    have h := even_finish (Ones (1+eps) l) (Z eps blank)
    have hl : J 1 (Ones (1+eps) l)=Ones (4+eps) l := by
      rw [j_ones]
      exact (rep_add [true] (3*1) (1+eps) l).trans (congrArg (fun n => Ones n l) (by omega))
    rw [hl] at h
    exact ⟨21,_,by omega,h,.double 3 (1+eps) b u eps tag (by omega) hb heps htag hu (by omega)⟩
  · let d := (3*a)/2
    by_cases hpar : a%2=0
    · have hkd : 3*a=2*d := by dsimp [d]; omega
      have hd : 3≤d := by omega
      let v := (d+eps)/2
      let r := (d+eps)%2
      have hv : d+eps=2*v+r := by dsimp [v,r]; omega
      have hr : r≤1 := by dsimp [r]; omega
      have h := even_defect_uniform d eps (4+eps) 0 v r hd (by omega) (by omega) l
      change run (evenDefectClock d 0 v) (B1 (P (2*d) (ZZ (Ones (4+eps) l))) (K (Z eps blank))) = _ at h
      rw [←hkd] at h
      have hpos : 0<evenDefectClock d 0 v := by simp [evenDefectClock]; omega
      exact ⟨_,_,hpos,h,.double _ _ b u r tag (by omega) hb hr htag hu (by omega)⟩
    · have hkd : 3*a=2*d+1 := by dsimp [d]; omega
      let e := (d+6+eps)/3
      let s := (d+6+eps)%3
      let z := e+d+eps+2
      have hes : d+6+eps=3*e+s := by dsimp [e,s]; omega
      have hs : s≤2 := by dsimp [s]; omega
      have hz : z=e+d+eps+2 := rfl
      have h₁ := odd_defect_uniform d eps (4+eps) 0 e s (by omega) (by omega) l
      change run (oddDefectClock d 0 e) (B1 (P (2*d+1) (ZZ (Ones (4+eps) l))) (K (Z eps blank))) =
        some (C0 (Ones s l) (Z (e+d+eps+2) blank)) at h₁
      rw [←hkd,←hz] at h₁
      have hpos : 0<oddDefectClock d 0 e := by simp [oddDefectClock]; omega
      have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hcases with h0|h1|h2
      · rw [h0] at h₁
        have h₂ := c0_nonterminal_zero (b-2) (Ones u (terminalTail tag)) (Z z blank)
        rw [show b-2+2=b by omega] at h₂
        exact ⟨_,_,by omega,chain h₁ h₂,.frame (b-2) u z 1 tag (by omega) (by omega) (by omega) htag hu (by omega)⟩
      · rw [h1] at h₁
        have h₂ := c0_nonterminal_one b (Ones u (terminalTail tag)) (Z z blank)
        exact ⟨_,_,by omega,chain h₁ h₂,.frame b u z 0 tag (by omega) (by omega) (by omega) htag hu (by omega)⟩
      · rw [h2] at h₁
        have h₂ := c0_nonterminal_two (b-1) (Ones u (terminalTail tag)) (Z z blank)
        rw [show b-1+1=b by omega] at h₂
        exact ⟨_,_,by omega,chain h₁ h₂,.frame (b-1) u z 1 tag (by omega) (by omega) (by omega) htag hu (by omega)⟩

#print axioms double_zero_total
#print axioms defect_payload_reduce

theorem lift_double_zero_total {c : BB6Coverage.Config} (k q b u rho tag : Nat) (hb : 7≤b) (hrho : rho≤1)
    (htag : tag≤2) (hu : tag=2 → u=0) (hm : 32≤2*k+3*q+2*b+u+terminalSize tag+3*rho)
    (hc : relative c=doubleSection k (3*q) b u rho tag) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧
    MarkedOutcome (2*k+3*q+2*b+u+terminalSize tag+3*rho+1) (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := double_zero_total k q b u rho tag hb hrho htag hu hm
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

#print axioms lift_double_zero_total
end H215
