import Std
set_option maxHeartbeats 800000
/-! Further exact scalar and first-contact geometry after the conditional
small-gate continuation.  The arithmetic is independent of the source
chronology: the latter must be supplied by the existing guarded paths. -/
namespace H023.SmallPhaseNext

structure Context (N s W : Nat) : Prop where
  scale : 3*s+75 ≤ N
  scaleMod : N%8=1
  evenLevel : s%2=0
  level : 2≤s
  rightMod : W%4=3
  rightLarge : 83≤W
  support : 2*s+W+10≤2*N

theorem pow8 (a : Nat) : 3^(2*a+2)%8=1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 2*(a+1)+2=(2*a+2)+2 by omega,Nat.pow_add,Nat.mul_mod,ih]

theorem powSize (a : Nat) : 3*(a+2)+75≤3^(a+4) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show a+1+4=(a+4)+1 by omega,Nat.pow_succ]
    omega

theorem context_of_power (s W : Nat) (hs : s%2=0) (h2 : 2≤s)
    (hw : W%4=3) (hl : 83≤W) (hb : 2*s+W+10≤2*3^(s+2)) :
    Context (3^(s+2)) s W := by
  have ha := powSize (s-2)
  rw [show s-2+2=s by omega,show s-2+4=s+2 by omega] at ha
  have hm := pow8 (s/2)
  rw [show 2*(s/2)+2=s+2 by omega] at hm
  exact ⟨ha,hm,hs,h2,hw,hl,hb⟩

def JD (N s : Nat) := 11*N+7*s+143
def JC (N s : Nat) := (13*N+5*s+115)/2
def W3 (s W : Nat) := 2*W+10*s+43
def jD (N s : Nat) := 2*N+8*s+149
def jC (N s : Nat) := (7*N+7*s+125)/2
def JD4 (N s : Nat) := 38*N+8*s+152
def JCo4 (N s : Nat) := (31*N+7*s+131)/2
def JCe4 (N s : Nat) := (31*N+7*s+129)/4
def WDo4 (s W : Nat) := 2*W+12*s+55
def WCo4 (s W : Nat) := 2*W+12*s+53
def WCe4 (s W : Nat) := 2*W+12*s+51

/-- D/A branch: the next distinguished drain stops at level s+3,
with an odd residual, so no additional history query is needed. -/
theorem D_next {N s W : Nat} (c : Context N s W) :
    jD N s+9*N=JD N s+3+(s+3) ∧
    jD N s<2*(9*N-1) ∧ jD N s%2=1 ∧
    8+2*(jD N s/2)+4*(9*N-1)=JD4 N s ∧
    W3 s W+2*(s+3)+6=WDo4 s W ∧
    JD4 N s%2=0 ∧ WDo4 s W%4=1 := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  have hw := c.rightMod
  dsimp [JD,jD,JD4,W3,WDo4]
  omega

/-- C branch: the very next drain uses the SAME level s+2 as the
previous gate. The trichotomy is exact, with no simulation. -/
theorem C_level {N s W : Nat} (c : Context N s W) :
    jC N s+3*N=JC N s+3+(s+2) ∧
    jC N s<2*(3*N-1) ∧
    (jC N s%2=1 ↔ s%4=2) ∧
    (jC N s%4=2 ↔ s%8=0) ∧
    (jC N s%4=0 ↔ s%8=4) := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  dsimp [JC,jC]
  omega

/-- The C branch at s=2 mod 4 restores the original F=1,W=3
distinguished parity after exactly one safe odd-low drain. This
does NOT validate the excursion's intervening historical labels. -/
theorem C_odd_restore {N s W : Nat} (c : Context N s W) (h : s%4=2) :
    8+2*(jC N s/2)+4*(3*N-1)=JCo4 N s ∧
    W3 s W+2*(s+2)+6=WCo4 s W ∧
    JCo4 N s%2=0 ∧ WCo4 s W%4=3 ∧
    (2*JCo4 N s+8-WCo4 s W)%4=1 := by
  have hs := c.scale
  have hn := c.scaleMod
  have hb := c.support
  have hw := c.rightMod
  dsimp [jC,JCo4,W3,WCo4]
  omega

/-- C at s=0 mod 8 instead uses the safe odd-half even-low
branch. Its frontier parity is not the old admissible class. -/
theorem C_even_safe {N s W : Nat} (c : Context N s W) (h : s%8=0) :
    3+jC N s/2+2*(3*N-1)=JCe4 N s ∧
    W3 s W+2*(s+2)+4=WCe4 s W ∧ WCe4 s W%4=1 := by
  have hn := c.scaleMod
  have hs := c.scale
  have hw := c.rightMod
  dsimp [jC,JCe4,W3,WCe4]
  omega

def dC (N s : Nat) := 9*N-(JC N s+s+12)
def kC (N s : Nat) := 6+3*(jC N s/2)
def F0 (N s W : Nat) := 2*N-(2*s+W+10)
def V0 (N s W : Nat) := F0 N s W+25
def mV0 (N : Nat) := 2*N+24
def F1 (N s W : Nat) := 4*N+37-(2*s+W)
def O1 (N s W : Nat) := F1 N s W+1
def mO1 (N s : Nat) := N-(s+28)
def Oend1 (N s W : Nat) := O1 N s W+(mO1 N s-1)

/-- The s=4 mod 8 branch makes another large gate, but every
possible target lies in two post-small-exit blocks. -/
theorem C_gate_geometry {N s W : Nat} (c : Context N s W) (h : s%8=4) :
    2*dC N s+7*s+139=5*N ∧
    4*kC N s=21*N+21*s+399 ∧
    2*(3*N-1)-2*(jC N s/2)-2=dC N s+3 ∧
    3≤dC N s ∧ dC N s%4=3 ∧ kC N s%2=0 ∧
    V0 N s W<dC N s ∧ dC N s≤Oend1 N s W ∧
    F1 N s W=V0 N s W+(mV0 N-2) ∧
    V0 N s W%4=2 ∧ O1 N s W%4=3 := by
  have hs := c.scale
  have hn := c.scaleMod
  have hl := c.rightLarge
  have hw := c.rightMod
  have hb := c.support
  dsimp [dC,kC,JC,jC,V0,F0,F1,mV0,O1,Oend1,mO1]
  omega

/-- A purely linear contact-shape lemma; keeping the coordinates
opaque avoids unfolding nested natural-number subtraction. -/
theorem V_contact_linear (N d v f k : Nat)
    (hd : d%4=3) (hv : v%4=2) (hn : N%8=1) (hk : k%2=0)
    (hl : v<d) (hu : d≤f) (hf : f=v+2*N+22) (hklarge : 2*N+24<k) :
    ∃ i : Nat, d=v+2*i+1 ∧ 2*i+3≤2*N+24 ∧
      let m := 2*N+24-2*i-2
      let pc := 2+2*i
      let rounds := (m-2)/2
      let j' := k-3-2*rounds
      let p' := pc+2+3*rounds
      4≤m ∧ m%4=0 ∧ m<k ∧ pc+m=2*N+24 ∧
      j'=k-m-1 ∧ j'%2=1 ∧
      p'=2*N+23+m/2 ∧ p'%2=1 := by
  let i := (d-v-1)/2
  have hi : d=v+2*i+1 := by dsimp [i]; omega
  have hi2 : 2*i+3≤2*N+24 := by omega
  let m := 2*N+24-2*i-2
  have hm0 : m%4=0 := by dsimp [m]; omega
  have hm1 : 4≤m := by dsimp [m]; omega
  have hm2 : m<k := by dsimp [m]; omega
  have hm3 : 2+2*i+m=2*N+24 := by dsimp [m]; omega
  have hj : k-3-2*((m-2)/2)=k-m-1 := by omega
  have hjm : (k-3-2*((m-2)/2))%2=1 := by omega
  have hp : (2+2*i)+2+3*((m-2)/2)=2*N+23+m/2 := by omega
  have hpm : ((2+2*i)+2+3*((m-2)/2))%2=1 := by omega
  exact ⟨i,hi,hi2,hm1,hm0,hm2,hm3,hj,hjm,hp,hpm⟩

/-- When the gate hits the first new V block, its contact is C
with an even positive terminal length divisible by four. The
ordinary counter rounds end at a terminal-double counter, not
an odd-low exit. Its exact remaining left index and pair count
are exposed, so the next proof obligation is sharply typed. -/
theorem C_gate_in_V {N s W : Nat} (c : Context N s W) (h : s%8=4)
    (hv : dC N s≤F1 N s W) :
    ∃ i : Nat, dC N s=V0 N s W+2*i+1 ∧
      2*i+3≤mV0 N ∧
      let m := mV0 N-2*i-2
      let pc := 2+2*i
      let rounds := (m-2)/2
      let j' := kC N s-3-2*rounds
      let p' := pc+2+3*rounds
      4≤m ∧ m%4=0 ∧ m<kC N s ∧ pc+m=mV0 N ∧
      j'=kC N s-m-1 ∧ j'%2=1 ∧
      p'=2*N+23+m/2 ∧ p'%2=1 := by
  obtain ⟨_,hk,_,_,hdm,hkm,hl,_,hf,hvm,_⟩ := C_gate_geometry c h
  have hs := c.scale
  have hf' : F1 N s W=V0 N s W+2*N+22 := by
    dsimp [mV0] at hf
    omega
  have hk' : 2*N+24<kC N s := by omega
  simpa only [mV0] using V_contact_linear N (dC N s) (V0 N s W)
    (F1 N s W) (kC N s) hdm hvm c.scaleMod hkm hl hv hf' hk'

theorem O_contact_linear (d f o m : Nat) (hs : o=f+1)
    (hm : 0<m) (hmo : m%2=1) (hd : d%4=3) (ho : o%4=3)
    (hl : f<d) (hu : d≤o+(m-1)) :
    ∃ i : Nat, d=o+4*i ∧ 4*i<m ∧ (m-4*i)%2=1 := by
  refine ⟨(d-o)/4, ?_⟩
  omega

/-- In the next O block the gate meets D, including its initial
D root. No expansion B/A/C singleton is in the target range. -/
theorem C_gate_in_O {N s W : Nat} (c : Context N s W) (h : s%8=4)
    (ho : F1 N s W<dC N s) :
    ∃ i : Nat, dC N s=O1 N s W+4*i ∧
      4*i<mO1 N s ∧ (mO1 N s-4*i)%2=1 := by
  obtain ⟨_,_,_,_,hdm,_,_,hu,_,_,hom⟩ := C_gate_geometry c h
  have hm : 0<mO1 N s ∧ mO1 N s%2=1 := by
    have hs := c.scale
    have hn := c.scaleMod
    have he := c.evenLevel
    clear h ho hdm hu hom c
    dsimp [mO1]
    omega
  exact O_contact_linear (dC N s) (F1 N s W) (O1 N s W) (mO1 N s)
    rfl hm.1 hm.2 hdm hom ho hu

def jCo5 (N s : Nat) := (13*N+9*s+143)/2
def JCo5 (N s : Nat) := (85*N+9*s+149)/2
def WCo5 (s W : Nat) := 2*W+14*s+65
def FCo4 (N s W : Nat) := 2*JCo4 N s+8-WCo4 s W
def mO4 (N s : Nat) := (23*N-(9*s+147))/2
def jCo6 (N s : Nat) := (31*N+11*s+163)/2
def dCo6 (N s : Nat) := 81*N-(JCo5 N s+s+14)

/-- Restoration is not merely a parity coincidence: one further
odd-low drain stays admissible. Then the next scalar residual is
even. It is a large gate iff s=2 mod 8, else a safe odd-half exit. -/
theorem C_restored_next {N s W : Nat} (c : Context N s W) (h : s%4=2) :
    jCo5 N s+9*N=JCo4 N s+3+(s+3) ∧
    jCo5 N s<2*(9*N-1) ∧ jCo5 N s%2=1 ∧
    8+2*(jCo5 N s/2)+4*(9*N-1)=JCo5 N s ∧
    WCo4 s W+2*(s+3)+6=WCo5 s W ∧
    JCo5 N s%2=0 ∧ WCo5 s W%4=3 ∧
    jCo6 N s+27*N=JCo5 N s+3+(s+4) ∧
    jCo6 N s<2*(27*N-1) ∧
    (jCo6 N s%4=0 ↔ s%8=2) ∧
    (jCo6 N s%4=2 ↔ s%8=6) := by
  have hs := c.scale
  have hn := c.scaleMod
  have hw := c.rightMod
  dsimp [jCo5,JCo4,JCo5,WCo4,WCo5,jCo6]
  omega

/-- At s=2 mod 8 the first restored large gate consults the
fresh odd block, not the history produced while parity was wrong.
The target is strictly inside that block and has odd right count. -/
theorem restored_gate_fresh_C {N s W : Nat} (c : Context N s W) (h : s%8=2) :
    2*dCo6 N s+11*s+177=77*N ∧
    2*(27*N-1)-2*(jCo6 N s/2)-2=dCo6 N s+3 ∧
    2*(9*N-1)-jCo5 N s=mO4 N s ∧
    FCo4 N s W%4=1 ∧ dCo6 N s%4=3 ∧
    FCo4 N s W+1<dCo6 N s ∧
    dCo6 N s<FCo4 N s W+mO4 N s ∧
    ∃ i : Nat, dCo6 N s=FCo4 N s W+1+2*i+1 ∧
      2*i+3≤mO4 N s ∧ (mO4 N s-2*i-2)%2=1 := by
  have hs := c.scale
  have hn := c.scaleMod
  have hw := c.rightMod
  have hl := c.rightLarge
  have hb := c.support
  refine ⟨?_,?_,?_,?_,?_,?_,?_,(dCo6 N s-FCo4 N s W-2)/2,?_⟩ <;>
    dsimp [dCo6,JCo5,jCo6,jCo5,FCo4,JCo4,WCo4,mO4] <;> omega

#print axioms context_of_power
#print axioms D_next
#print axioms C_level
#print axioms C_odd_restore
#print axioms C_even_safe
#print axioms C_gate_geometry
#print axioms C_gate_in_V
#print axioms C_gate_in_O
#print axioms C_restored_next
#print axioms restored_gate_fresh_C
end H023.SmallPhaseNext
