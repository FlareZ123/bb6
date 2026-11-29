import PureHighFeeder
import Lean.Elab.Tactic.Omega

/-! Exact all-k predecessor classification for H^h F followed by a
small-second boundary, feeding the infinite single-Far terminal family. -/
set_option maxHeartbeats 300000
namespace BB6.Agent31F321ResetHistory
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart

theorem high_then_far_shape {h r c A D : Nat}
    (hw : Run (List.replicate h .high ++ [.far]) r c A D) :
    ∃ a d, Run (List.replicate h .high) r c a d ∧
      3*a+1≤d ∧ A=4*a+6 ∧ D=d-3*a := by
  induction h generalizing r c with
  | zero =>
    simp only [List.replicate_zero,List.nil_append] at hw
    cases hw with
    | far h1 h2 ht =>
      cases ht
      exact ⟨r,c,Run.nil r c,h2,rfl,rfl⟩
  | succ h ih =>
    simp only [List.replicate_succ,List.cons_append] at hw
    cases hw with
    | high hg ht =>
      obtain ⟨a,d,hw,hg',ha,hd⟩ := ih ht
      exact ⟨a,d,Run.high hg hw,hg',ha,hd⟩

private theorem p_le (h m : Nat) (hle : h≤m) : 2^h≤2^m :=
  Nat.pow_le_pow_right (by decide) hle

private theorem p_div8 {h : Nat} (hh : 3≤h) : 2^h%8=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hh
  rw [hj,Nat.pow_add,show (2:Nat)^3=8 by decide]
  omega

private theorem middle_bounds_num {a k P V : Nat}
    (ha : 14*a+21*k+50=8*P) (hp : 42*k+100<P)
    (hl : 7*a+10≤V) (hu : V≤15*a+21) : 3*P<V ∧ V<9*P := by omega

/-- All possible High/Far-only feeder epochs ending in a single Far before
    their boundary. No bound on h or k. Equal and Far-to-small are impossible.
    Every remaining candidate has k=2 mod4 and one of two exact predecessors. -/
theorem one_far_feeder {k h r c R : Nat} {kind : ResetKind}
    (hc : c=1∨c=2) (hr2 : r%2=0) (hout : kind.second=1)
    (hdanger : 7*R+168*k+190=2^(24*k+27))
    (hepoch : Epoch (List.replicate h .high ++ [.far],kind) r c R) :
    k%4=2 ∧ kind=.middleOdd ∧
    ((c=1 ∧ h=scaleExp k+1 ∧ 14*r+357*k+414=120*2^scaleExp k) ∨
     (c=2 ∧ h=scaleExp k ∧ 14*r+357*k+414=78*2^scaleExp k)) := by
  rcases hepoch with ⟨A,D,hw,hr⟩
  obtain ⟨a,d,hh,hfar,hA,hD⟩ := high_then_far_shape hw
  have ⟨hd,hs⟩ := high_replicate_balances hh
  have hsum : d=D+3*a := by omega
  clear hD hfar
  let m := scaleExp k
  let P := 2^m
  let V := 2^h*(c+3)
  have hV : V=d+3 := hd.symm
  have hP : 42*k+100<P := scale_large k
  have hm : m=24*k+21 := rfl
  have hm3 : 3≤m := by omega
  have hP8 : P%8=0 := p_div8 hm3
  have hpow : 2^(24*k+27)=64*P := by
    have he : 24*k+27=m+6 := by rfl
    rw [he,Nat.pow_add]
    change P*64=64*P
    exact Nat.mul_comm P 64
  rw [hpow] at hdanger
  have hR8 : R%8=6 := by omega
  have hlow : h≤m → 2^h≤P := fun hh => p_le h m hh
  have hhigh : m<h → 2*P≤2^h := by
    intro hh
    have hp := p_le (m+1) h (by omega)
    rw [Nat.pow_succ] at hp
    omega
  cases kind with
  | middleEven => simp [ResetKind.second] at hout
  | farTwo => simp [ResetKind.second] at hout
  | equal =>
    simp only [Reset] at hr
    omega
  | farOne =>
    simp only [Reset] at hr
    have hlowV : 8*P<V := by omega
    have hhiV : V<10*P := by omega
    rcases hc with hc | hc
    · have hv : V=4*2^h := by dsimp [V]; rw [hc]; omega
      by_cases hh : h≤m+1
      · have hp := p_le h (m+1) hh
        rw [Nat.pow_succ] at hp
        omega
      · have hp := p_le (m+2) h (by omega)
        rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
        omega
    · have hv : V=5*2^h := by dsimp [V]; rw [hc]; omega
      by_cases hh : h≤m
      · have hp:=hlow hh; omega
      · have hp:=hhigh (by omega); omega
  | middleOdd =>
    simp only [Reset] at hr
    have ha : 14*a+21*k+50=8*P := by omega
    have hVL : 7*a+10≤V := by omega
    have hVU : V≤15*a+21 := by omega
    have ⟨hlowV,hhiV⟩ := middle_bounds_num ha hP hVL hVU
    have hhpos : 0<h := by
      by_cases hz : h=0
      · have hv : V=c+3 := by simp [V,hz]
        omega
      · omega
    have hV2 : V%2=0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤h by omega)
      dsimp [V]
      rw [hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
      omega
    have ha2 : a%2=0 := by omega
    have hk4 : k%4=2 := by omega
    have hch : (c+h)%2=1 := by omega
    refine ⟨hk4,rfl,?_⟩
    rcases hc with hc | hc
    · have hv : V=4*2^h := by dsimp [V]; rw [hc]; omega
      have hh : h=m+1 := by
        by_cases hlt : h≤m
        · by_cases hlt' : h<m
          · have hp:=p_le (h+1) m (by omega)
            rw [Nat.pow_succ] at hp
            omega
          · omega
        · by_cases hgt : m+1<h
          · have hp:=p_le (m+2) h (by omega)
            rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
            omega
          · omega
      left
      refine ⟨hc,hh,?_⟩
      rw [hh,Nat.pow_succ] at hv
      change V=4*(P*2) at hv
      change 14*r+357*k+414=120*P
      omega
    · have hv : V=5*2^h := by dsimp [V]; rw [hc]; omega
      have hh : h=m := by
        by_cases hlt : h<m
        · have hp:=p_le (h+1) m (by omega)
          rw [Nat.pow_succ] at hp
          omega
        · by_cases hgt : m<h
          · have hp:=hhigh (by omega); omega
          · omega
      right
      refine ⟨hc,hh,?_⟩
      rw [hh] at hv
      change V=5*P at hv
      change 14*r+357*k+414=78*P
      omega

/-- Source-root form: no parity assumptions on the first anchor beyond
    positive-time authentic reachability. -/
theorem one_far_feeder_root {k h n r c R : Nat} {kind : ResetKind}
    (hn : 0<n) (hroot : SourceRun n 1 1 r c) (hc : c=1∨c=2)
    (hout : kind.second=1)
    (hdanger : 7*R+168*k+190=2^(24*k+27))
    (hepoch : Epoch (List.replicate h .high ++ [.far],kind) r c R) :
    k%4=2 ∧ kind=.middleOdd ∧
    ((c=1 ∧ h=scaleExp k+1 ∧ 14*r+357*k+414=120*2^scaleExp k) ∨
     (c=2 ∧ h=scaleExp k ∧ 14*r+357*k+414=78*2^scaleExp k)) :=
  one_far_feeder hc (small_source_parity hn hroot hc).1 hout hdanger hepoch

#print axioms high_then_far_shape
#print axioms one_far_feeder
#print axioms one_far_feeder_root
end BB6.Agent31F321ResetHistory
