import H215ShortCorr
namespace H215
set_option maxHeartbeats 2000000
attribute [local irreducible] run

/-- Only one bounded-inner corridor row creates the already known
critical marked pair, now with accumulated triples. The other eleven
rows return to the balanced section grammar. -/
inductive WideCorrOutcome (mass : Nat) : Config → Prop
  | balanced {c : Config} (hc : BalancedSection mass c) : WideCorrOutcome mass c
  | critical (k v : Nat) (hk : 14≤k) (hv : 3*v+1≤k)
      (hm : mass≤2*k+3*v+6) :
      WideCorrOutcome mass (B1 (P k (Ones 1 (pairSuffix 1))) (K (Z v blank)))

theorem wideCorr_weaken {m n : Nat} {c : Config} (h : m≤n)
    (hc : WideCorrOutcome n c) : WideCorrOutcome m c := by
  cases hc with
  | balanced hb => exact .balanced (balanced_weaken h hb)
  | critical k v hk hv hm => exact .critical k v hk hv (by omega)

theorem short_corr_discharge (b tag m z : Nat) (hb : 1≤b) (hB : b≤6)
    (ht : tag≤1) (hm : 15≤m) (hz : 1≤z) (hbal : 3*z≤m) :
    ∃ n c, 0<n ∧ run n
      (corridorPayload b 0 m z tag)=some c ∧
      WideCorrOutcome (2*b+2*m+3*z+3*tag-2) c := by
  have h := short_corr_transfer b tag m hb hB ht (by omega) (Z z blank)
  have hc : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  have ht' : tag=0 ∨ tag=1 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl
  · change run (82+(4*(m-2)+10)) (corridorPayload 1 0 m z 0) =
        some (B1 (P (3+(m-2)) (Ones 1 (pairSuffix 1))) (K (Z z blank))) at h
    exact ⟨_,_,by omega,h,.critical _ z (by omega) (by omega) (by omega)⟩
  · change run (162+(4*(m-2)+10)) (corridorPayload 1 0 m z 1) =
        some (terminalScanR (6+(m-2)) 0 z 0 0) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (6+(m-2)) 0 z 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 0=0 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (138+(4*(m-0)+10)) (corridorPayload 2 0 m z 0) =
        some (terminalScanR (6+(m-0)) 0 z 0 1) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (6+(m-0)) 0 z 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 1=3 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (42+(4*(m-0)+10)) (corridorPayload 2 0 m z 1) =
        some (terminalScanR (2+(m-0)) 0 z 0 0) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (2+(m-0)) 0 z 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 0=0 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (90+(4*(m-0)+10)) (corridorPayload 3 0 m z 0) =
        some (terminalScanR (4+(m-0)) 0 z 0 1) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (4+(m-0)) 0 z 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 1=3 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (88+(4*(m-0)+10)) (corridorPayload 3 0 m z 1) =
        some (terminalScanR (4+(m-0)) 0 z 0 1) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (4+(m-0)) 0 z 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 1=3 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (240+(4*(m-2)+10)) (corridorPayload 4 0 m z 0) =
        some (terminalScanR (7+(m-2)) 0 z 0 1) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (7+(m-2)) 0 z 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 1=3 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (1040+(4*(m-6)+10)) (corridorPayload 4 0 m z 1) =
        some (terminalScanR (16+(m-6)) 0 z 0 1) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (16+(m-6)) 0 z 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 1=3 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (368+(4*(m-2)+10)) (corridorPayload 5 0 m z 0) =
        some (terminalScanR (10+(m-2)) 0 z 0 1) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (10+(m-2)) 0 z 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 1=3 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (140+(4*(m-0)+10)) (corridorPayload 5 0 m z 1) =
        some (B1 (P (3+(m-0)) (ZZ (Ones 4 (compactTail 3)))) (K (Z z blank))) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_compact_defect (3+(m-0)) z 4 0 3 (by omega) (by omega) (by omega) (by omega)
    rw [show compactSize 3=5 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (134+(4*(m-0)+10)) (corridorPayload 6 0 m z 0) =
        some (terminalScanR (6+(m-0)) 0 z 0 0) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (6+(m-0)) 0 z 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 0=0 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · change run (134+(4*(m-0)+10)) (corridorPayload 6 0 m z 1) =
        some (terminalScanR (6+(m-0)) 1 z 0 0) at h
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (6+(m-0)) 1 z 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [show terminalSize 0=0 by rfl] at ho
    exact ⟨_,c,by omega,chain h h₂,.balanced (balanced_weaken (by omega) ho)⟩

theorem wide_critical_return (k q rho b tag : Nat) (hk : 14≤k) (hrho : rho≤1)
    (hb : 2≤b) (hB : b≤7) (ht : tag≤1) (hbal : 3*(3*q+1)≤2*k) :
    ∃ n c, 0<n ∧ run n (doubleSection k (3*q+1) b 0 rho tag)=some c ∧
      WideCorrOutcome (2*k+3*q+1+2*b+3*tag+3*rho) c := by
  have h₁ := double_one_corridor k q b 0 rho tag (by omega) hrho
  obtain ⟨n,c,hn,h₂,ho⟩ := short_corr_discharge (b-1) tag (k+2*rho+1) (q+1)
    (by omega) (by omega) ht (by omega) (by omega) (by omega)
  exact ⟨_,c,by omega,chain h₁ h₂,wideCorr_weaken (by omega) ho⟩

#print axioms short_corr_discharge
#print axioms wide_critical_return
end H215
