import H215CriticalPost
import H215Cert
namespace H215.Compressed
/-- Literal endpoint from the previously kernel-replayed H215Certified282,
    kept separately so it can be connected without replaying the long walk. -/
def root282Cfg : Cfg :=
  ⟨Q.A,false,[⟨[true,true],0,2⟩,⟨[false,true],0,1746239⟩,
    ⟨[true],3,402975⟩,⟨[false,true],3,19342877⟩,⟨[true,true,true],0,4835716⟩],
    [⟨[true,false,true],1746239,1⟩]⟩
def root282Canonical : Cfg :=
  ⟨Q.A,false,c11 (cp 873120 (co 402975 (cp 9671438 (co 4835716 [])))),co 1 []⟩
theorem root282_sem : sem root282Cfg = doubleSection 873120 402975 9671438 4835716 0 0 := by
  have he : sem root282Cfg = sem root282Canonical := sameCfg_sound (by decide)
  rw [he]
  simp only [root282Canonical,sem,read_cp,read_co,read_c11,read_nil]
  rfl

attribute [local irreducible] run
/-- Plug in the prior replay theorem after rewriting exact_endpoint.
    The input is the full blank-root reachability statement, not a sampled
    prepared configuration. No new evaluation of the old trace is needed. -/
theorem root282_to_marked
    (h : run 130177570855276769999 (A0 blank blank)=some (sem root282Cfg)) :
    ∃ n c, 130177570855276769999<n ∧ run n (A0 blank blank)=some c ∧
      MarkedOutcome 26327808 c := by
  rw [root282_sem] at h
  obtain ⟨m,c,hm,hr,ho⟩ := double_zero_total 873120 134325 9671438 4835716 0 0
    (by omega) (by omega) (by omega) (by omega) (by decide)
  exact ⟨_,c,by omega,chain h hr,markedOutcome_weaken (by decide) ho⟩

#print axioms root282_sem
#print axioms root282_to_marked
end H215.Compressed
