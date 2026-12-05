import Std

/-! Arithmetic of the first new-history gate following the H023 direct
two-zero exit. All quantities are ordinary natural integers. The source
identities and chronological certificate composition are separate. -/
namespace H023.SmallPhase

def J0 (N s : Nat) := N-s-9
def J1 (N : Nat) := 2*N+22
def J2 (N s : Nat) := 5*N+s+29
def mO (N s : Nat) := N-s-28
def mV (N s : Nat) := J2 N s+2
def depth (N s : Nat) := 4*N-(2*s+41)
def pairs (N s : Nat) := 3*N+3*s+57
def F1 (N s W : Nat) := 4*N+37-(2*s+W)
def Ostart (N s W : Nat) := F1 N s W+1
def Oend (N s W : Nat) := 5*N+9-(3*s+W)
def Vstart (N s W : Nat) := Oend N s W+5
def F2 (N s W : Nat) := 10*N+43-(2*s+W)
def W1 (s W : Nat) := W+2*s+15
def WO (s W : Nat) := W+4*s+17
def WV (s W : Nat) := W+4*s+19
def W2 (s W : Nat) := W+4*s+23
def WI (s W : Nat) := W+6*s+27
def W3 (s W : Nat) := 2*W+10*s+43
def JD (N s : Nat) := J2 N s+2*pairs N s
def JC (N s : Nat) := J2 N s+2+(pairs N s-4)/2

/-- All the arithmetic arguments only need these linear and congruence
properties. They hold for an even-level direct small exit on the
post-admissible-seed orbit, where W is the pre-drain right frontier. -/
structure Context (N s W : Nat) : Prop where
  scale : s+29 ≤ N
  scaleMod : N%4=1
  evenLevel : s%2=0
  rightMod : W%4=3
  rightLarge : 83≤W
  support : 2*s+W+10≤2*N

theorem pow_mod_four (a : Nat) : 3^(2*a+2)%4=1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 2*(a+1)+2=(2*a+2)+2 by omega,Nat.pow_add,Nat.mul_mod,ih]

theorem pow_size (a : Nat) : a+31≤3^(a+4) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show a+1+4=(a+4)+1 by omega,Nat.pow_succ]
    omega

theorem scale_properties (s : Nat) (hs : s%2=0) (h2 : 2≤s) :
    s+29≤3^(s+2) ∧ 3^(s+2)%4=1 := by
  have h := pow_size (s-2)
  have he : s-2+4=s+2 := by omega
  rw [he] at h
  have hm := pow_mod_four (s/2)
  have hf : 2*(s/2)+2=s+2 := by omega
  rw [hf] at hm
  exact ⟨by omega,hm⟩

/-- The immediate scalar drain after the small exit uses level s+1,
with an odd residual, and the next one uses level s+2, with an even
half-residual. The latter is a large gate with the displayed depth
and pair count. The two inequalities in each block identify the
residual's exact stop, rather than a heuristic choice of level. -/
theorem scalar_levels {N s W : Nat} (c : Context N s W) :
    let j1 := N+s+26
    let r1 := N-1
    let h1 := j1/2
    let j2 := 2*N+2*s+34
    let r2 := 3*N-1
    let h2 := j2/2
    j1+N=J1 N+s+1+3 ∧ j1<2*r1 ∧ j1%2=1 ∧
    8+2*h1+4*r1=J2 N s ∧ 2*r1-2*h1-1=mO N s ∧
    j2+3*N=J2 N s+s+2+3 ∧ j2<2*r2 ∧ j2%2=0 ∧ h2%2=0 ∧
    2*r2-2*h2-2=depth N s+3 ∧ 6+3*h2=pairs N s ∧
    3≤depth N s ∧ depth N s%4=3 ∧ pairs N s%2=0 := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  dsimp [J1,J2,mO,depth,pairs]
  omega

/-- The two freshly generated unary blocks contain the next request.
In particular it cannot consult any pre-small-exit historical record.
All F values here refer to actual left coordinates measured from S. -/
theorem geometry {N s W : Nat} (c : Context N s W) :
    F1 N s W+W1 s W=2*J1 N+8 ∧
    F2 N s W+W2 s W=2*J2 N s+8 ∧
    Oend N s W=Ostart N s W+(mO N s-1) ∧
    F2 N s W=Vstart N s W+(mV N s-2) ∧
    F1 N s W+5≤depth N s ∧ depth N s<F2 N s W ∧
    Ostart N s W%4=3 ∧ Oend N s W%2=1 ∧
    Vstart N s W%2=0 ∧ F2 N s W%4=2 := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  have hw := c.rightMod
  have hl := c.rightLarge
  have hb := c.support
  dsimp [F1,F2,Ostart,Oend,Vstart,W1,W2,J1,J2,mO,mV,depth]
  omega

/-- A request in the first of the new blocks is a D first contact,
at a valid ordinary zero-block round, with odd terminal length. -/
theorem in_O {N s W : Nat} (c : Context N s W)
    (h : depth N s≤Oend N s W) :
    ∃ i : Nat, depth N s=Ostart N s W+2*i+2 ∧
      2*i+3≤mO N s ∧ (mO N s-2*i-2)%2=1 := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  have hw := c.rightMod
  have hl := c.rightLarge
  have hb := c.support
  refine ⟨(depth N s-Ostart N s W-2)/2, ?_⟩
  dsimp [depth,Ostart,F1,Oend,mO] at *
  omega

/-- A request outside the O block either lands on A/C in the five-cell
expansion or on C in the following V block. In particular it never
lands on the intervening B contact. -/
theorem after_O {N s W : Nat} (c : Context N s W)
    (h : Oend N s W<depth N s) :
    depth N s=Oend N s W+2 ∨ depth N s=Oend N s W+4 ∨
    ∃ i : Nat, depth N s=Vstart N s W+2*i+1 ∧
      2*i+3≤mV N s := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  have hw := c.rightMod
  have hl := c.rightLarge
  have hb := c.support
  by_cases h2 : depth N s=Oend N s W+2
  · exact Or.inl h2
  by_cases h4 : depth N s=Oend N s W+4
  · exact Or.inr (Or.inl h4)
  right; right
  refine ⟨(depth N s-Vstart N s W-1)/2, ?_⟩
  dsimp [depth,Oend,Vstart,mV,J2] at *
  omega

/-- Every new C contact has enough even terminal ones for an odd
low-counter exit BEFORE a terminal-double boundary. This is the
important guard that avoids a new unsolved nested counter. -/
theorem C_guard_expansion {N s W : Nat} (c : Context N s W) :
    (pairs N s-3)%2=1 ∧ (mV N s)%2=0 ∧
      pairs N s≤mV N s := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  dsimp [pairs,mV,J2]
  omega

theorem C_guard_block {N s W i : Nat} (c : Context N s W)
    (h : depth N s=Vstart N s W+2*i+1) (hi : 2*i+3≤mV N s) :
    let m := mV N s-2*i-2
    (2+2*i)+m=mV N s ∧ m=6*N+85-W ∧
    m%2=0 ∧ pairs N s≤m := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  have hw := c.rightMod
  have hl := c.rightLarge
  have hb := c.support
  dsimp [depth,Vstart,Oend,mV,J2] at h hi
  dsimp [mV,J2,pairs]
  omega

/-- Exact index of the successful return through either a transplanted
D in O, or an A expansion contact. -/
theorem DA_return {N s : Nat} :
    JD N s=11*N+7*s+143 := by
  simp [JD,J2,pairs]; omega

/-- The odd-low counter followed by the even drain. Its result depends
only on p_c+m_c, not the position of the C contact in V. -/
theorem C_return {N s W pc m : Nat} (c : Context N s W)
    (hsum : pc+m=mV N s) (hm : m%2=0) (hge : pairs N s≤m) :
    let k := pairs N s
    let h := (k-4)/2
    let p' := pc+2+3*h+3
    let m' := m-2*h-2
    m'≥2 ∧ m'%2=0 ∧ 0<p' ∧ p'+m'-3=JC N s ∧
    2*JC N s=13*N+5*s+115 := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  dsimp [pairs,mV,J2] at hsum hge
  dsimp [pairs,JC,J2]
  omega

/-- All three branches give the SAME new right frontier, despite
different counter indices and different local return mechanisms. -/
theorem right_frontier {s W : Nat} :
    WI s W+WO s W+6=W3 s W+7 ∧
    WI s W+WV s W+4=W3 s W+7 := by
  simp [WI,WO,WV,W3] <;> omega

/-- New parity after the exact return. The C branch at s=2 mod 4
returns to F=1 mod 4; the other cases have F=3 mod 4. -/
theorem final_parity {N s W : Nat} (c : Context N s W) :
    W3 s W%4=1 ∧ JD N s%2=0 ∧
    JC N s%2=(s/2)%2 ∧
    (2*JD N s+8-W3 s W)%4=3 ∧
    (2*JC N s+8-W3 s W)%4=(3+2*((s/2)%2))%4 := by
  have hs := c.scale
  have hn := c.scaleMod
  have he := c.evenLevel
  have hw := c.rightMod
  have hl := c.rightLarge
  have hb := c.support
  dsimp [W3,JD,JC,J2,pairs]
  omega

#print axioms scale_properties
#print axioms scalar_levels
#print axioms geometry
#print axioms in_O
#print axioms after_O
#print axioms C_guard_expansion
#print axioms C_guard_block
#print axioms DA_return
#print axioms C_return
#print axioms right_frontier
#print axioms final_parity
end H023.SmallPhase
