import SmallGatePhaseNext
namespace H023.SmallPhaseNext
set_option maxHeartbeats 800000
/-- Necessary lower bound on W for the first post-small-exit gate
to hit C instead of D/A.  It follows simply from being beyond the
odd block's final cell. -/
theorem first_C_right_lower {N s W : Nat} (c : Context N s W)
    (h : Oend1 N s W<4*N-(2*s+41)) :
    N+50<W+s := by
  have hb := c.support
  have hs := c.scale
  dsimp [Oend1,O1,F1,mO1] at h
  omega

/-- The C contact's terminal count is determined by the distance
to the end of the first even block, not by the size of the tape. -/
theorem V_contact_mass {N s W i : Nat} (c : Context N s W)
    (h : s%8=4) (hi : dC N s=V0 N s W+2*i+1)
    (hr : 2*i+3≤mV0 N) :
    2*(mV0 N-2*i-2)+2*W=3*N+3*s+215 := by
  have hd := (C_gate_geometry c h).1
  have hb := c.support
  clear c h
  dsimp [V0,F0] at hi
  dsimp [mV0] at hr ⊢
  omega

/-- A terminal-double counter after the second C contact admits
an odd-counter reset phase on a *prefix* of its left word.
The first C branch forces enough W to make level s+1 exact.
The residual is odd, so the prefix exits with two leading zeros;
the double-one marker then has a safe finish. -/
theorem V_tail_return_linear (N s W m k : Nat)
    (hs : 3*s+75≤N) (hn : N%8=1) (he : s%2=0)
    (hw : N+50<W+s) (hm : 2*m+2*W=3*N+3*s+215)
    (hm4 : m%4=0) (hmpos : 4≤m) (hk : m+2≤k)
    (hke : k%2=0) :
    let jp := k-m-1
    let pp := 2*N+23+m/2
    let a := pp-N+s+3
    let h := a/2
    let P := 2+3*h
    let M := 2*(N-1)-2*h-1
    let J := 2*(P+jp+3+M-1)+4
    0<pp ∧ 0<jp ∧ jp%2=1 ∧
    a+N=(pp-1)+3+(s+1) ∧ a%2=1 ∧ a<2*(N-1) ∧
    0<M ∧ M%2=1 ∧
    J+3*(m/2)=5*N+s+29+2*k := by
  have hmb : 2*m≤N+5*s+113 := by omega
  have hpp : 2*N+23+m/2≤3*N-s-5 := by omega
  let pp := 2*N+23+m/2
  let a := pp-N+s+3
  have ha : a+N=(pp-1)+3+(s+1) := by dsimp [a,pp]; omega
  have hao : a%2=1 := by dsimp [a,pp]; omega
  have hab : a<2*(N-1) := by dsimp [a,pp] at *; omega
  let h := a/2
  let P := 2+3*h
  let M := 2*(N-1)-2*h-1
  have hM : 0<M ∧ M%2=1 := by dsimp [M,h]; omega
  have hj : 0<k-m-1 ∧ (k-m-1)%2=1 := by omega
  have hJ : 2*(P+(k-m-1)+3+M-1)+4+3*(m/2)=5*N+s+29+2*k := by
    have hPM : P+M=2*N+h-1 := by dsimp [P,M,h]; omega
    have hpp' : pp=2*N+23+m/2 := rfl
    have hh : h=a/2 := rfl
    omega
  exact ⟨by omega,hj.1,hj.2,ha,hao,hab,hM.1,hM.2,hJ⟩

/-- Both second-gate return branches have the same frontier
update. The V-contact branch has two extra reset contributions
in addition to the double entry and ordinary final odd drain. -/
theorem second_gate_frontier (s W : Nat) :
    (W3 s W+2*(s+2))+(W+4*s+17)-1=3*W+16*s+63 ∧
    (W3 s W+2*(s+2))+(W+2*s+11)+4+2*(s+1)+6-7=
      3*W+16*s+63 := by
  dsimp [W3]
  omega

#print axioms first_C_right_lower
#print axioms V_contact_mass
#print axioms V_tail_return_linear
#print axioms second_gate_frontier

end H023.SmallPhaseNext
