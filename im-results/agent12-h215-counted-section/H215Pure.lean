import H215FTotal
namespace H215

def terminalTail (tag : Nat) : Tape :=
  if tag=0 then blank else if tag=1 then markTail else c0Tail 2

def terminalSize (tag : Nat) : Nat :=
  if tag=0 then 0 else if tag=1 then 3 else 11

def terminalSection (k j r tag : Nat) : Config :=
  A0 (pre [true,true] (P k (Ones j (terminalTail tag)))) (cons true (Z r blank))

/-- The lower bound is on the nominal length of the displayed section.
    All three terminal tags here end in a 1 when nonempty. -/
def TerminalOutcome (mass : Nat) (c : Config) : Prop :=
  ∃ k j r tag, 7≤k ∧ r≤1 ∧ tag≤2 ∧ (tag=2 → j=0) ∧
    mass≤2*k+j+3*r+terminalSize tag ∧ c=terminalSection k j r tag

def c0Size (s : Nat) : Nat := if s=2 then 11 else 3

theorem c0_terminal_outcome (s a r mass : Nat) (hr : r≤1)
    (hk : 7≤c0Base s+3*a)
    (hm : mass≤2*(c0Base s+3*a)+3*r+c0Size s) :
    TerminalOutcome mass
      (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s))) (cons true (Z r blank))) := by
  by_cases hs : s=2
  · subst s
    exact ⟨_,0,r,2,hk,hr,by omega,by omega,hm,rfl⟩
  · have ht : c0Tail s=markTail := by simp [c0Tail,hs,markTail]; rfl
    have hm' : mass≤2*(c0Base s+3*a)+3*r+3 := by simpa [c0Size,hs] using hm
    rw [ht]
    exact ⟨_,0,r,1,hk,hr,by omega,by omega,hm',rfl⟩

attribute [local irreducible] run

/-- Uniform terminal defect return, covering ordinary and residual
    right corridors, both parities, and up to two extra terminal ones.
    Its explicit mass grows by at least three. -/
theorem terminal_defect_total (k q p rho : Nat) (hk : 6≤k) (hp : p≤2)
    (hrho : rho≤1) (hm : 25≤2*k+3*q+p+3*rho) :
    ∃ t c, 0<t ∧
      run t (B1 (P k (ZZ (Ones p blank))) (V (2*rho) (cons false (Z (q+1) blank)))) = some c ∧
      TerminalOutcome (2*k+3*q+p+3*rho+3) c := by
  let d := k/2
  have hd : 3≤d := by dsimp [d]; omega
  by_cases he : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    let a := (d+q+rho)/2
    let r := (d+q+rho)%2
    have hsum : d+q+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 7≤3*a+3 := by omega
    have hcases : rho=0 ∨ rho=1 := by omega
    rcases hcases with rfl|rfl
    · have h := even_defect_general d q a r (by omega) hd (Ones p blank)
      have hl : Ones (d-3) (Ones p blank) = Ones (d-3+p) blank := rep_add [true] (d-3) p blank
      rw [hl] at h
      rw [hkd]
      refine ⟨_,_,by omega, h,3*a+3,d-3+p,r,0,hlarge,hr,by omega,by omega,?_,rfl⟩
      change 2*(2*d)+3*q+p+3*0+3≤2*(3*a+3)+(d-3+p)+3*r+0
      omega
    · have h := residual_even_from_B d (q+1) a r hd (by omega) (Ones p blank)
      have hl : Ones (d-2) (Ones p blank) = Ones (d-2+p) blank := rep_add [true] (d-2) p blank
      rw [hl] at h
      rw [hkd]
      refine ⟨_,_,by omega,h,3*a+3,d-2+p,r,0,hlarge,hr,by omega,by omega,?_,rfl⟩
      change 2*(2*d)+3*q+p+3*1+3≤2*(3*a+3)+(d-2+p)+3*r+0
      omega
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p+rho)/3
    let s := (d+2+p+rho)%3
    let z := e+d+q+2+rho
    let a := (z-c0Eat s)/2
    let r := (z-c0Eat s)%2
    have hes : d+2+p+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hce : c0Eat s≤2 := by unfold c0Eat; split <;> omega
    have hzr : z=c0Eat s+2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hz : z=e+d+q+2+rho := rfl
    have hlarge : 7≤c0Base s+3*a := by
      by_cases h : s=2
      · simp only [c0Base,c0Eat,h,ite_true] at *
        omega
      · simp only [c0Base,c0Eat,h,ite_false] at *
        omega
    have hgrowth : 2*k+3*q+p+3*rho+3≤2*(c0Base s+3*a)+3*r+c0Size s := by
      by_cases h : s=2
      · simp only [c0Base,c0Eat,c0Size,h,ite_true] at *
        omega
      · simp only [c0Base,c0Eat,c0Size,h,ite_false] at *
        omega
    have hout := c0_terminal_outcome s a r _ hr hlarge hgrowth
    have hcases : rho=0 ∨ rho=1 := by omega
    rcases hcases with rfl|rfl
    · have h := odd_unary_tail_exit d q p e s a r hs (by omega) (by omega)
      rw [hkd]
      refine ⟨_,_,by omega,h,?_⟩
      simpa only [hkd] using hout
    · have h₁ := residual_odd_phase d q p e s (by omega) blank
      have h₂ := c0_exit s a r hs
      rw [show e+d+q+3=c0Eat s+2*a+r by omega] at h₁
      rw [hkd]
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      simpa only [hkd] using hout

#print axioms terminal_defect_total

theorem terminalOutcome_weaken {a b : Nat} {c : Config} (h : a≤b) (hc : TerminalOutcome b c) :
    TerminalOutcome a c := by
  obtain ⟨k,j,r,s,hk,hr,hs,hj,hm,he⟩ := hc
  exact ⟨k,j,r,s,hk,hr,hs,hj,Nat.le_trans h hm,he⟩

def terminalEntryCost (rho : Nat) : Nat := if rho=0 then 10 else 22

theorem terminal_entry_uniform (rho : Nat) (hrho : rho≤1) (l : Tape) :
    run (terminalEntryCost rho) (A0 (pre [true,true] l) (cons true (Z rho blank))) =
    some (B1 l (V (2*rho) (cons false (Z 1 blank)))) := by
  have hc : rho=0 ∨ rho=1 := by omega
  rcases hc with rfl|rfl
  · exact entry l
  · exact residual_entry l

theorem terminal_drain_uniform (k q rho : Nat) (hrho : rho≤1) (l : Tape) :
    run (terminalEntryCost rho+(6*(k+2*rho)+9)*q)
      (A0 (pre [true,true] (P k (J q l))) (cons true (Z rho blank))) =
      some (B1 (P k l) (V (2*rho) (cons false (Z (q+1) blank)))) := by
  have h₁ := terminal_entry_uniform rho hrho (P k (J q l))
  have h₂ := b_drain_general_iter k (2*rho) q l (Z 1 blank)
  have hz : Z q (Z 1 blank) = Z (q+1) blank := rep_add [true,false,true] q 1 blank
  rw [hz] at h₂
  exact chain h₁ h₂

/-- All six unary residues (mod 3, with either right parity), for all
    sufficiently large bare sections. The section length increases, and
    the leading alternating count remains at least seven. -/
theorem bare_terminal_total (k j rho : Nat) (hk : 7≤k) (hrho : rho≤1)
    (hm : 26≤2*k+j+3*rho) :
    ∃ t c, 0<t ∧ run t (terminalSection k j rho 0)=some c ∧
      TerminalOutcome (2*k+j+3*rho+1) c := by
  let q := j/3
  let s := j%3
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j blank = J q (Ones s blank) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n blank) hjs).trans (rep_add [true] (3*q) s blank).symm
  have hblank : ZZ blank=blank := by
    change cons false (cons false blank)=blank
    simp only [terminal_one_blank0]
  have hc : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hc with h0|h1|h2
  · have h₁ := terminal_drain_uniform k q rho hrho (ZZ (Ones 0 blank))
    have h₁' : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (terminalSection k j rho 0)=
        some (B1 (P k (ZZ (Ones 0 blank))) (V (2*rho) (cons false (Z (q+1) blank)))) := by
      unfold terminalSection terminalTail
      simp only [ite_true,hL,h0]
      rw [show ZZ (Ones 0 blank)=Ones 0 blank from hblank] at h₁ ⊢
      exact h₁
    obtain ⟨t,c,ht,h₂,hout⟩ := terminal_defect_total k q 0 rho (by omega) (by omega) hrho (by omega)
    exact ⟨_,c,by omega,chain h₁' h₂,terminalOutcome_weaken (by omega) hout⟩
  · have h₁ := terminal_entry_uniform rho hrho (P k (J q (cons true blank)))
    have h₁' : run (terminalEntryCost rho) (terminalSection k j rho 0)=
        some (B1 (P k (J q (cons true blank))) (V (2*rho) (cons false (Z 1 blank)))) := by
      unfold terminalSection terminalTail
      simp only [ite_true,hL,h1,one_cons_eq]
      exact h₁
    have h₂ := terminal_one_scan k q (2*rho) 0 (by omega)
    simp only [Nat.add_zero] at h₂
    have h₃ : ∃ t c, 0<t ∧
        run t (B1 (P (k+2*rho+1) (ZZ (Ones 2 blank))) (K (Z (q+2) blank)))=some c ∧
        TerminalOutcome (2*(k+2*rho+1)+3*(q+2)+2+3*0+3) c := by
      exact terminal_defect_total (k+2*rho+1) (q+2) 2 0 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,c,ht,h₃,hout⟩ := h₃
    exact ⟨_,c,by omega,chain (chain h₁' h₂) h₃,terminalOutcome_weaken (by omega) hout⟩
  · have htail : pre [true,true,false] blank=Ones 2 blank := by
      change cons true (cons true (cons false blank))=_
      rw [terminal_one_blank0]
      rfl
    have h₁ := terminal_drain_uniform k q rho hrho (pre [true,true,false] blank)
    have h₁' : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (terminalSection k j rho 0)=
        some (B1 (P k (pre [true,true,false] blank)) (V (2*rho) (cons false (Z (q+1) blank)))) := by
      unfold terminalSection terminalTail
      simp only [ite_true,hL,h2]
      rw [←htail]
      exact h₁
    have h₂ := two_general (k-1) (2*rho) blank (Z (q+1) blank)
    rw [show k-1+1=k by omega] at h₂
    have hz : Z 1 (Z (q+1) blank)=Z ((q+1)+1) blank := by
      simp only [Z,rep_add]; congr 1; omega
    rw [hz] at h₂
    obtain ⟨t,c,ht,h₃,hout⟩ := terminal_defect_total (k-1) (q+1) 0 rho (by omega) (by omega) hrho (by omega)
    exact ⟨_,c,by omega,chain (chain h₁' h₂) h₃,terminalOutcome_weaken (by omega) hout⟩

theorem lift_bare_terminal_total {c : BB6Coverage.Config} (k j rho : Nat)
    (hk : 7≤k) (hrho : rho≤1) (hm : 26≤2*k+j+3*rho)
    (hc : relative c = terminalSection k j rho 0) :
    ∃ t e, 0<t ∧ BB6Coverage.run table t c = some e ∧
      TerminalOutcome (2*k+j+3*rho+1) (relative e) := by
  obtain ⟨t,d,ht,h,hd⟩ := bare_terminal_total k j rho hk hrho hm
  have h' : run t (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  refine ⟨t,e,ht,he,?_⟩
  rw [her]
  exact hd

#print axioms bare_terminal_total
#print axioms lift_bare_terminal_total
end H215
