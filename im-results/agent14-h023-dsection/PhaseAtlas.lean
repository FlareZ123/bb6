import PhaseInterface
namespace H023.Frontier
open H023.SmallPhaseNext

def pO1 (N s : Nat) := 4+3*((N+s+26)/2)
def J2 (N s : Nat) := 5*N+s+29
def P1 (N s : Nat) := (J2 N s-4)/2
def V1 (N s W : Nat) := Oend1 N s W+5
def F2 (N s W : Nat) := 10*N+43-(2*s+W)
def d1 (N s : Nat) := 4*N-(2*s+41)
def k1 (N s : Nat) := 3*N+3*s+57

/-- Certified post-small-exit blocks. Every root and contact here is
reachable from the same blank-source prefix. The contact predicates
retain the first-visit proof, not just an endpoint. -/
structure PhaseAtlas (N s W : Nat) : Prop where
  v0 : ReachU (V0 N s W) 1 (mV0 N)
  o1 : ReachU (O1 N s W) (pO1 N s) (mO1 N s)
  o1contact : Hist (O1 N s W) .D (unary (pO1 N s) (mO1 N s))
  oend : ReachU (Oend1 N s W) (P1 N s) 1
  v1 : ReachU (V1 N s W) 1 (J2 N s+2)
  c2 : ReachC (F2 N s W) (J2 N s) 1 5
  g1 : ReachGate (F2 N s W+8) (d1 N s+3) (k1 N s)

set_option maxHeartbeats 3000000 in
/-- After the direct two-zero exit, construct both fresh blocks and
the large gate, with no premise about historical labels. -/
theorem build_phase_atlas (op : PhaseOps) {N s W : Nat}
    (c : Context N s W) (hN : N=3^(s+2))
    (h : ReachC (F0 N s W) (N-s-9) 1 5) : PhaseAtlas N s W := by
  obtain ⟨hs,hn,he,hlevel,hw,hl,hb⟩ := c
  have hp : N=3*3^(s+1) := by rw [hN,show s+2=s+1+1 by omega,Nat.pow_succ,Nat.mul_comm]
  let j := 2*3^(s+1)-6
  have hj : j+3^(s+1)=N-s-9+3+s := by dsimp [j]; omega
  have hstop : j<2*(3^(s+1)-1) := by dsimp [j]; omega
  have hje : j%2=0 := by dsimp [j]; omega
  have hz := drainEven h hj hstop hje
  have hq : 2+3*(j/2)=2*((N-7)/2) := by dsimp [j]; omega
  have hm : 2*(3^(s+1)-1)-2*(j/2)-1=2+1 := by dsimp [j]; omega
  rw [hq,hm] at hz
  have hg := op.z_gate hz
  have hk : 2*((N-7)/2)+4=8+(N-11) := by omega
  rw [hk] at hg
  have hu := op.small_finish hg
  have hv := op.zero_block hu 5 (by decide)
  have he1 : N-11+10+2*5=N+9 := by omega
  rw [he1,show 11-2*5=1 by decide] at hv
  have hx := op.expand hv
  have hv0 : ReachU (V0 N s W) 1 (mV0 N) := by
    simpa only [V0,mV0,show 2*(N+9)+6=2*N+24 by omega,
      show F0 N s W+1+7+2+2*5+5=F0 N s W+25 by omega] using hx
  have hmV : mV0 N=2*(N+11)+2 := by dsimp [mV0]; omega
  have hv0' := hv0
  rw [hmV] at hv0'
  have hc1 := op.even_entry hv0' (by omega)
  have hc1' : ReachC (F1 N s W) (2*N+22) 1 5 := by
    simpa only [show V0 N s W+2*(N+11)=F1 N s W by dsimp [V0,F0,F1]; omega,
      show 1+2*(N+11)-1=2*N+22 by omega] using hc1
  let j1 := N+s+26
  have hj1 : j1+3^((s+1)+1)=2*N+22+3+(s+1) := by
    rw [←hN]; dsimp [j1]; omega
  have hstop1 : j1<2*(3^((s+1)+1)-1) := by rw [←hN]; dsimp [j1]; omega
  have hodd1 : j1%2=1 := by dsimp [j1]; omega
  obtain ⟨ho1,hoc⟩ := drainOdd hc1' hj1 hstop1 hodd1
  have hmo : 2*(3^((s+1)+1)-1)-2*(j1/2)-1=mO1 N s := by
    rw [←hN]; dsimp [j1,mO1]; omega
  rw [hmo] at ho1 hoc
  have ho1' : ReachU (O1 N s W) (pO1 N s) (mO1 N s) := ho1
  have hoc' : Hist (O1 N s W) .D (unary (pO1 N s) (mO1 N s)) := hoc
  let hO := (mO1 N s-1)/2
  have hmO : mO1 N s=2*hO+1 := by dsimp [hO,mO1]; omega
  have hoe := op.zero_block ho1' hO (by omega)
  have hoe' : ReachU (Oend1 N s W) (P1 N s) 1 := by
    have hpO : pO1 N s+2*hO=P1 N s := by dsimp [pO1,P1,J2,hO,mO1]; omega
    simpa only [show O1 N s W+2*hO=Oend1 N s W by dsimp [Oend1]; omega,
      hpO,show mO1 N s-2*hO=1 by omega] using hoe
  have hv1 := op.expand hoe'
  have hv1' : ReachU (V1 N s W) 1 (J2 N s+2) := by
    simpa only [V1,show 2*P1 N s+6=J2 N s+2 by dsimp [P1,J2]; omega] using hv1
  have hv1'' := hv1'
  rw [show J2 N s+2=2*(J2 N s/2)+2 by dsimp [J2]; omega] at hv1''
  have hc2 := op.even_entry hv1'' (by omega)
  have hc2' : ReachC (F2 N s W) (J2 N s) 1 5 := by
    simpa only [show V1 N s W+2*(J2 N s/2)=F2 N s W by dsimp [V1,Oend1,O1,F1,mO1,J2,F2]; omega,
      show 1+2*(J2 N s/2)-1=J2 N s by dsimp [J2]; omega] using hc2
  have hp2 : 3^((s+2)+1)=3*N := by rw [Nat.pow_succ,←hN,Nat.mul_comm]
  let j2 := 2*N+2*s+34
  have hj2 : j2+3^((s+2)+1)=J2 N s+3+(s+2) := by rw [hp2]; dsimp [j2,J2]; omega
  have hstop2 : j2<2*(3^((s+2)+1)-1) := by rw [hp2]; dsimp [j2]; omega
  have he2 : j2%2=0 := by dsimp [j2]; omega
  have hz2 := drainEven hc2' hj2 hstop2 he2
  rw [hp2] at hz2
  have hq2 : 2+3*(j2/2)=2*((k1 N s-4)/2) := by dsimp [j2,k1]; omega
  have hm2 : 2*(3*N-1)-2*(j2/2)-1=(d1 N s+3)+1 := by dsimp [j2,d1]; omega
  rw [hq2,hm2] at hz2
  have hg1 := op.z_gate hz2
  have hg1' : ReachGate (F2 N s W+8) (d1 N s+3) (k1 N s) := by
    simpa only [show F2 N s W+1+7=F2 N s W+8 by omega,
      show 2*((k1 N s-4)/2)+4=k1 N s by dsimp [k1]; omega] using hg1
  exact ⟨hv0,ho1',hoc',hoe',hv1',hc2',hg1'⟩

#print axioms build_phase_atlas
end H023.Frontier
