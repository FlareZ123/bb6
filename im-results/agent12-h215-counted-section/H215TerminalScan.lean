import H215Frame
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] run

def scanRight (v rho : Nat) : Tape := V (2*rho) (cons false (Z (v+1) blank))
def terminalScanR (k j v rho tag : Nat) : Config := B1 (P k (Ones j (terminalTail tag))) (scanRight v rho)
def terminalScan (k j v tag : Nat) : Config := terminalScanR k j v 0 tag

theorem scan_drain (k q v rho : Nat) (l : Tape) :
  run ((6*(k+2*rho)+9)*q) (B1 (P k (J q l)) (scanRight v rho)) =
  some (B1 (P k l) (scanRight (q+v) rho)) := by
  have h := b_drain_general_iter k (2*rho) q l (Z (v+1) blank)
  have hz : Z q (Z (v+1) blank)=Z (q+v+1) blank :=
    (rep_add [true,false,true] q (v+1) blank).trans (congrArg (fun n => Z n blank) (by omega))
  rw [hz] at h
  exact h

theorem scan_two (k v rho : Nat) (hk : 1≤k) (l : Tape) :
  run (6*(k+2*rho)+9) (B1 (P k (pre [true,true,false] l)) (scanRight v rho)) =
  some (B1 (P (k-1) (ZZ l)) (scanRight (v+1) rho)) := by
  have h := two_general (k-1) (2*rho) l (Z (v+1) blank)
  rw [show k-1+2*rho+1=k+2*rho by omega,show k-1+1=k by omega] at h
  have hz : Z 1 (Z (v+1) blank)=Z (v+1+1) blank :=
    (rep_add [true,false,true] 1 (v+1) blank).trans (congrArg (fun n => Z n blank) (by omega))
  rw [hz] at h
  exact h

theorem marked_one_scan_v (k q v rho : Nat) (hk : 2≤k+2*rho) :
  run ((6*(k+2*rho)+9)*q+2*k+5+(4*(k+2*rho-2)+42))
    (B1 (P k (J q (Ones 1 markTail))) (scanRight v rho)) =
  some (B1 (P (k+2*rho-2) (ZZ (Ones 4 (P 1 markTail)))) (K (Z (q+v+1) blank))) := by
  have h₁ := one_zero_block k q (2*rho) (cons true blank) (Z (v+1) blank)
  have hz : Z q (Z (v+1) blank)=Z (q+v+1) blank :=
    (rep_add [true,false,true] q (v+1) blank).trans (congrArg (fun n => Z n blank) (by omega))
  unfold pushCorridor at h₁
  rw [hz] at h₁
  have h₂ := marked_one_bridge (k+2*rho-2) (Z (q+v) blank)
  rw [show k+2*rho-2+3=k+2*rho+1 by omega] at h₂
  have hz₂ : Z 1 (Z (q+v) blank)=Z (q+v+1) blank := by
    exact (rep_add [true,false,true] 1 (q+v) blank).trans (congrArg (fun n => Z n blank) (by omega))
  rw [hz₂] at h₂
  exact chain h₁ h₂

/-- Recycle a terminal B1 cut carrying arbitrarily many accumulated triples.
    The bound is on the nominal length of the displayed payload and triples. -/
theorem terminal_scan_residual_total (k j v rho tag : Nat) (hk : 7≤k) (hrho : rho≤1) (htag : tag≤2) (hj : tag=2 → j=0)
    (hm : 32≤2*k+j+3*v+3*rho+terminalSize tag) :
  ∃ n c, 0<n ∧ run n (terminalScanR k j v rho tag)=some c ∧
    MarkedOutcome (2*k+j+3*v+3*rho+terminalSize tag+1) c := by
  let q := j/3
  let s := j%3
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j (terminalTail tag)=J q (Ones s (terminalTail tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (terminalTail tag)) hjs).trans (rep_add [true] (3*q) s (terminalTail tag)).symm
  have hblank : ZZ blank=blank := by change cons false (cons false blank)=blank; simp only [terminal_one_blank0]
  have ht : tag=0 ∨ tag=1 ∨ tag=2 := by omega
  rcases ht with rfl|rfl|rfl
  · rw [show terminalSize 0=0 by decide] at hm ⊢
    have hc : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hc with h0|h1|h2
    · have h₁ := scan_drain k q v rho blank
      have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 0)=some (B1 (P k (ZZ (Ones 0 blank))) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h0]
        simpa [terminalTail,Ones,rep,hblank] using h₁
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_total k (q+v) 0 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain he h₂,.terminal (terminalOutcome_weaken (by omega) ho)⟩
    · have he : terminalScanR k j v rho 0=B1 (P k (J q (cons true blank))) (scanRight v rho) := by
        unfold terminalScanR
        rw [hL,h1]
        rfl
      have h₁ := terminal_one_scan k q (2*rho) v (by omega)
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_total (k+2*rho+1) (q+v+2) 2 0 (by omega) (by omega) (by omega) (by omega)
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,.terminal (terminalOutcome_weaken (by omega) ho)⟩
    · have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 0)=some (B1 (P k (pre [true,true,false] blank)) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h2]
        have hl : Ones 2 (terminalTail 0)=pre [true,true,false] blank := by
          change cons true (cons true blank)=cons true (cons true (cons false blank))
          rw [terminal_one_blank0]
        rw [hl]
        exact scan_drain k q v rho _
      have h₂ := scan_two k (q+v) rho (by omega) blank
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_total (k-1) (q+v+1) 0 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,.terminal (terminalOutcome_weaken (by omega) ho)⟩
  · rw [show terminalSize 1=3 by decide] at hm ⊢
    have hc : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hc with h0|h1|h2
    · have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 1)=some (B1 (P k (ZZ (Ones 1 blank))) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h0]
        exact scan_drain k q v rho _
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_total k (q+v) 1 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain he h₂,.terminal (terminalOutcome_weaken (by omega) ho)⟩
    · have he : terminalScanR k j v rho 1=B1 (P k (J q (Ones 1 markTail))) (scanRight v rho) := by
        unfold terminalScanR
        rw [hL,h1]
        rfl
      have h₁ := marked_one_scan_v k q v rho (by omega)
      obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_total (k+2*rho-2) (q+v+1) 4 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,markedOutcome_weaken (by omega) ho⟩
    · have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 1)=some (B1 (P k (pre [true,true,false] (pairSuffix 0))) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h2]
        exact scan_drain k q v rho _
      have h₂ := scan_two k (q+v) rho (by omega) (pairSuffix 0)
      obtain ⟨n,c,hn,h₃,ho⟩ := pair_defect_total (k-1) (q+v+1) 0 rho 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,markedOutcome_weaken (by omega) ho⟩
  · have hj0 := hj rfl
    rw [hj0] at hm ⊢
    rw [show terminalSize 2=11 by decide] at hm ⊢
    obtain ⟨n,c,hn,h,ho⟩ := pair_defect_total k v 4 rho 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨n,c,hn,h,markedOutcome_weaken (by omega) ho⟩

#print axioms terminal_scan_residual_total

theorem terminal_scan_total (k j v tag : Nat) (hk : 7≤k) (htag : tag≤2) (hj : tag=2 → j=0)
    (hm : 32≤2*k+j+3*v+terminalSize tag) :
  ∃ n c, 0<n ∧ run n (terminalScan k j v tag)=some c ∧
    MarkedOutcome (2*k+j+3*v+terminalSize tag+1) c := by
  exact terminal_scan_residual_total k j v 0 tag hk (by omega) htag hj hm

/-- The remaining marked-frame obstruction is now exactly a defect before
    a large terminal payload. Both branches retain a lower mass bound. -/
inductive FrameReduced (mass : Nat) : Config → Prop
  | section {c} (h : MarkedOutcome mass c) : FrameReduced mass c
  | defect (a k j eps tag : Nat) (hk : 7≤k) (he : eps≤1) (ht : tag≤2) (hj : tag=2 → j=0)
      (hm : mass≤6*a+2+4+eps+2*k+j+terminalSize tag+3*eps) :
      FrameReduced mass (B1 (P (3*a) (ZZ (Ones (4+eps) (P k (Ones j (terminalTail tag)))))) (K (Z eps blank)))

theorem inner_frame_marked_reduce (b t z : Nat) (hb : 12≤b) (ht : 1≤t) (hz : 2≤z) :
  ∃ n c, 0<n ∧ run n (innerFrame b t z 1)=some c ∧ FrameReduced (2*b+3*t+1+3+3*z) c := by
  obtain ⟨n,k,j,r,tag,hn,hk,hr,htg,hj,hm,h₁⟩ := unary_frame_scan b t hb ht (pre [true,false,false] (Z z blank))
  let l := P k (Ones j (terminalTail tag))
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with h0|h1
  · rw [h0] at h₁
    have h₂ := a_marker1100 l (Z z blank)
    dsimp [l] at h₂
    rw [Padd] at h₂
    obtain ⟨m,c,hmp,h₃,ho⟩ := terminal_scan_total (1+k) j z tag (by omega) htg hj (by omega)
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,.section (markedOutcome_weaken (by omega) ho)⟩
  · rw [h1,show z=z-1+1 by omega,frame_odd_align] at h₁
    rw [show z-1+1=z by omega] at h₁
    have h₂ := a_sweep k 1 (Ones j (terminalTail tag)) (K (Z (z-1) blank))
    let a := (z-2)/2
    let eps := (z-2)%2
    have ha : z-1=2*a+1+eps := by dsimp [a,eps]; omega
    have he : eps≤1 := by dsimp [eps]; omega
    have hcases : eps=0 ∨ eps=1 := by omega
    rcases hcases with he0|he1
    · have h₃ := nested_odd_triples_core a (P (k+3*1) (Ones j (terminalTail tag)))
      rw [show 2*a+1=z-1 by omega] at h₃
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.defect a _ j 0 tag (by omega) (by omega) htg hj (by omega)⟩
    · have h₃ := nested_even_triples_core a (P (k+3*1) (Ones j (terminalTail tag)))
      rw [show 2*a+2=z-1 by omega] at h₃
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.defect a _ j 1 tag (by omega) (by omega) htg hj (by omega)⟩

#print axioms inner_frame_marked_reduce

theorem lift_terminal_scan_residual_total {c : BB6Coverage.Config} (k j v rho tag : Nat)
    (hk : 7≤k) (hrho : rho≤1) (htag : tag≤2) (hj : tag=2 → j=0)
    (hm : 32≤2*k+j+3*v+3*rho+terminalSize tag) (hc : relative c = terminalScanR k j v rho tag) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧ MarkedOutcome (2*k+j+3*v+3*rho+terminalSize tag+1) (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := terminal_scan_residual_total k j v rho tag hk hrho htag hj hm
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

#print axioms lift_terminal_scan_residual_total
end H215
