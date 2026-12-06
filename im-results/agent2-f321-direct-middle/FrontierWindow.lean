import FrontierVirtual
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleVirtual
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent31F321Density

/-- Equal is a second possible small-boundary producer. Its virtual low
    seed is (L/2+7,L/2), regardless of the high coefficient. -/
theorem equal_virtual_seed {s : Small} {T a : Nat}
    (hr : Rep s T) (hp : 1≤s.p) (hT : T=2*a+6) :
    VRep (s.p-1) a a (s.low/2+7) (s.low/2) := by
  unfold Rep at hr
  have he : s.p=(s.p-1)+1 := by omega
  have hpow : 2^s.p*s.q=2*(2^(s.p-1)*s.q) := by
    have hh : 2^s.p=2^(s.p-1)*2 := by
      calc
        2^s.p = 2^((s.p-1)+1) := by congr 1 <;> omega
        _ = _ := Nat.pow_succ 2 (s.p-1)
    rw [hh]
    ac_rfl
  rw [hpow] at hr
  exact ⟨s.q,s.q,by omega,by omega⟩

theorem equal_window {s : Small} {T a n : Nat}
    (hr : Rep s T) (hT : T=2*a+6) (hroot : Root a a)
    (hp : n+3≤s.p) (ha : 2^(n+3)≤a+2) :
    accepts n (s.low/2+7) (s.low/2) := by
  exact root_virtual_window hroot (equal_virtual_seed hr (by omega) hT)
    (by omega) ha (by omega)

private theorem low_le_scale (k : Nat) : 168*k+176≤2^(24*k+23) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 24*(k+1)+23=(24*k+23)+24 by omega,Nat.pow_add,
      show (2:Nat)^24=16777216 by decide]
    omega

/-- Wide virtual window for any exact direct history. The hypotheses
    are exactly the danger balance, compact exponent budget, depth bound
    and inverse quarter-rank estimate, with no numerical scan. -/
theorem wide_window_arithmetic {k T A p D n : Nat}
    (hd : 7*T+168*k+176=2^(24*k+27))
    (hp : 24*k+21≤p+2*D) (hD : D≤k+8)
    (hT : T≤4^D*A) (hn : n≤22*k+1) :
    n+4≤p ∧ 4*2^(n+3)≤A := by
  have hl := low_le_scale k
  rw [show 24*k+27=(24*k+23)+4 by omega,Nat.pow_add,
    show (2:Nat)^4=16 by decide] at hd
  have ht : 2^(24*k+23)≤T := by omega
  have he : 4^D≤2^(2*k+16) := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hcap := Nat.le_trans hT (Nat.mul_le_mul_right A he)
  have hsplit : 2^(24*k+23)=2^(2*k+16)*2^(22*k+7) := by
    rw [←Nat.pow_add]
    congr 1 <;> omega
  rw [hsplit] at ht
  have hA : 2^(22*k+7)≤A := Nat.le_of_mul_le_mul_left
    (Nat.le_trans ht hcap) (Nat.pow_pos (by decide))
  refine ⟨by omega,?_⟩
  have hm := Nat.pow_le_pow_right (by decide : 0<2) (show n+5≤22*k+7 by omega)
  rw [show n+5=(n+3)+2 by omega,Nat.pow_add,show (2:Nat)^2=4 by decide] at hm
  exact Nat.le_trans (by simpa [Nat.mul_comm] using hm) hA

#print axioms equal_virtual_seed
#print axioms equal_window
#print axioms wide_window_arithmetic

end BB6.Agent2F321DirectMiddleVirtual
