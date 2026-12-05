import H215DoubleTwo
namespace H215
set_option maxHeartbeats 1000000
attribute [local irreducible] run

def corridorPayload (b u v z tag : Nat) : Config :=
  B1 (P b (Ones u (terminalTail tag))) (cons false (V v (cons false (Z z blank))))

/-- The residue-one separator transfers the complete outer alternating block
    to a right corridor, retaining the accumulated triple suffix. -/
theorem double_one_corridor (k q b u rho tag : Nat) (hb : 1≤b) (hrho : rho≤1) :
  run (terminalEntryCost rho+(6*(k+2*rho)+9)*q+2*k+3)
    (doubleSection k (3*q+1) b u rho tag)=
  some (corridorPayload (b-1) u (k+2*rho+1) (q+1) tag) := by
  let l := P (b-1) (Ones u (terminalTail tag))
  have hl : Ones 1 (P b (Ones u (terminalTail tag)))=pre [true,false,true] l := by
    dsimp [l]
    rw [show b=b-1+1 by omega]
    rfl
  have h₁ := terminal_entry_uniform rho hrho (P k (J q (pre [true,false,true] l)))
  have h₂ := one_block k q (2*rho) l (Z 1 blank)
  unfold pushCorridor at h₂
  have hz : Z q (Z 1 blank)=Z (q+1) blank := rep_add [true,false,true] q 1 blank
  rw [hz] at h₂
  have h := chain h₁ h₂
  have hs : Ones (3*q+1) (P b (Ones u (terminalTail tag)))=J q (pre [true,false,true] l) := by
    rw [←hl,j_ones]
    exact (rep_add [true] (3*q) 1 (P b (Ones u (terminalTail tag)))).symm
  unfold doubleSection
  rw [hs]
  rw [show terminalEntryCost rho+(6*(k+2*rho)+9)*q+2*k+3=terminalEntryCost rho+((6*(k+2*rho)+9)*q+2*k+3) by omega]
  exact h

inductive DoubleOutcome (mass : Nat) : Config → Prop
  | section {c : Config} : MarkedOutcome mass c → DoubleOutcome mass c
  | cut {c : Config} : PayloadCut mass c → DoubleOutcome mass c
  | corridor (b u v z tag : Nat) (hb : 7≤b) (hv : 8≤v) (hz : 1≤z) (htag : tag≤2) (hu : tag=2 → u=0)
      (hm : mass≤2*b+u+2*v+3*z+terminalSize tag) :
      DoubleOutcome mass (corridorPayload b u v z tag)

/-- Total reduction of all separator residues. The corridor output is a
    distinct proof obligation, not a claim of global closure. -/
theorem double_all_reduce (k j b u rho tag : Nat) (hk : 7≤k) (hb : 8≤b)
    (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0)
    (hm : 32≤2*k+j+2*b+u+terminalSize tag+3*rho) :
  ∃ n c, 0<n ∧ run n (doubleSection k j b u rho tag)=some c ∧
    DoubleOutcome (2*k+j+2*b+u+terminalSize tag+3*rho+1) c := by
  let q := j/3
  have h : j=3*q ∨ j=3*q+1 ∨ j=3*q+2 := by dsimp [q]; omega
  rcases h with h0|h1|h2
  · rw [h0] at hm ⊢
    obtain ⟨n,c,hn,he,ho⟩ := double_zero_total k q b u rho tag (by omega) hrho htag hu hm
    exact ⟨n,c,hn,he,.section ho⟩
  · rw [h1]
    have he := double_one_corridor k q b u rho tag (by omega) hrho
    exact ⟨_,_,by omega,he,.corridor (b-1) u (k+2*rho+1) (q+1) tag (by omega) (by omega) (by omega) htag hu (by omega)⟩
  · rw [h2]
    obtain ⟨n,c,hn,he,ho⟩ := double_two_reduce k q b u rho tag hk hb hrho htag hu
    have heq : 2*k+(3*q+2)+2*b+u+terminalSize tag+3*rho+1=2*k+3*q+3+2*b+u+terminalSize tag+3*rho := by omega
    rw [heq]
    exact ⟨n,c,hn,he,.cut ho⟩

theorem lift_double_all_reduce {c : BB6Coverage.Config} (k j b u rho tag : Nat) (hk : 7≤k) (hb : 8≤b)
    (hrho : rho≤1) (htag : tag≤2) (hu : tag=2 → u=0)
    (hm : 32≤2*k+j+2*b+u+terminalSize tag+3*rho)
    (hc : relative c=doubleSection k j b u rho tag) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧
    DoubleOutcome (2*k+j+2*b+u+terminalSize tag+3*rho+1) (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := double_all_reduce k j b u rho tag hk hb hrho htag hu hm
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

#print axioms double_one_corridor
#print axioms double_all_reduce
#print axioms lift_double_all_reduce
end H215
