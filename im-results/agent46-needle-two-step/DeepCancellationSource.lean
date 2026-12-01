import SpaceNeedleClosed
import DeepCancellationArithmetic

namespace BB6.Agent46DeepCancellation
open BusyBeaver.M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD
open BB6.Agent48.SpaceNeedle

/-- The arithmetic edge is sufficient for an actual successful transition
of the original Space Needle high-level reduction. -/
theorem legalParent_source (b p m : Nat) (h : legalParent b p m) :
    2≤p ∧ 2≤b ∧ highLevelNext (.N (p-2))=some (.N (b-2)) := by
  rcases h with ⟨hm,Q,hQ,hodd,he,hp⟩
  let w := m-1
  let q := (Q-3)/2
  have hQeq : Q=2*q+3 := by dsimp [q]; omega
  have hme : m=w+1 := by dsimp [w]; omega
  have hpow : 2^m=2*2^w := by rw [hme,Nat.pow_succ']
  have hpw : p=2^w*Q := hp
  have hmul : (2^m+3)*Q=2*p+3*Q := by
    rw [hpow,Nat.add_mul,Nat.mul_assoc,←hpw]
  rw [hmul,hQeq] at he
  have hb : b=p+w+3*(q+1) := by omega
  have ho : p=oddTower q w+2 := by
    rw [oddTower_factor,←hQeq]
    exact hpw
  have hpl : 2≤p := by omega
  have hbl : 2≤b := by omega
  refine ⟨hpl,hbl,(highLevelNext_iff_oddTower (p-2) (b-2)).mpr ⟨q,w,?_,?_⟩⟩ <;> omega

/-- An infinite family of four consecutive successful transitions ending
at an actual stopping configuration of the original high-level machine.
The first forward transition has unbounded inverse denominator index m.
No assertion is made about reachability of these synthetic initial states
from the machine's blank-start configuration. -/
theorem original_three_one_chain (z : Nat) :
    let k := 1172+2500*z
    ∃ m b1 b2 b3 b4 : Nat,
      z≤m ∧ 82≤m ∧ legalParent b3 b4 m ∧
      highLevelNext (.N (b4-2))=some (.N (b3-2)) ∧
      highLevelNext (.N (b3-2))=some (.N (b2-2)) ∧
      highLevelNext (.N (b2-2))=some (.N (b1-2)) ∧
      highLevelNext (.N (b1-2))=some (.N (2^(k*m-4)-2)) ∧
      highLevelNext (.N (2^(k*m-4)-2))=none := by
  let k := 1172+2500*z
  obtain ⟨m,b1,b2,b3,b4,hz,hm,h1,h2,h3,h4,_,_⟩ := three_one_actual_chain z
  change legalParent (2^(k*m-4)) b1 1 at h1
  have h1s := legalParent_source _ _ _ h1
  have h2s := legalParent_source _ _ _ h2
  have h3s := legalParent_source _ _ _ h3
  have h4s := legalParent_source _ _ _ h4
  have hk : 2≤k := by dsimp [k]; omega
  have he : 1≤k*m-4 := by
    have hh := Nat.mul_le_mul hk hm
    omega
  let e := k*m-4-1
  have hpow : 2^(k*m-4)=haltTower e+2 := by
    have hh := haltTower_power e
    have heq : e+1=k*m-4 := by dsimp [e]; omega
    rw [heq] at hh
    exact hh.symm
  have hhalt : highLevelNext (.N (2^(k*m-4)-2))=none := by
    have hh : 2^(k*m-4)-2=haltTower e := by omega
    rw [hh]
    simpa [highLevelNext] using scan_haltTower e 0
  exact ⟨m,b1,b2,b3,b4,hz,hm,h4,h4s.2.2,h3s.2.2,h2s.2.2,h1s.2.2,hhalt⟩

#print axioms legalParent_source
#print axioms original_three_one_chain
end BB6.Agent46DeepCancellation
