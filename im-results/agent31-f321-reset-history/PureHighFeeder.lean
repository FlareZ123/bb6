import ResetHistoryAffine
import Lean.Elab.Tactic.Omega

/-! The entire H^h / small-second feeder class into the known infinite
H^(24k+22) F dangerous family. This uses exact guards, including Equal
and Far-to-small, and all k; it is not an observed residue sweep. -/
set_option maxHeartbeats 400000
namespace BB6.Agent31F321ResetHistory
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart

def scaleExp (k : Nat) : Nat := 24*k+21

theorem scale_large (k : Nat) : 42*k+100 < 2^scaleExp k := by
  have hp : k+1≤2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hle : k+21≤scaleExp k := by unfold scaleExp; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hle
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at hpow
  omega

theorem high_replicate_balances {h r c a d : Nat}
    (hw : Run (List.replicate h .high) r c a d) :
    d+3=2^h*(c+3) ∧ a+d=r+c+h := by
  induction h generalizing r c with
  | zero =>
    simp only [List.replicate_zero] at hw
    cases hw
    simp
  | succ h ih =>
    rw [List.replicate_succ] at hw
    cases hw with
    | high hg ht =>
      have ⟨hd,hs⟩ := ih ht
      rw [Nat.pow_succ]
      have he : 2^h*(2*c+3+3)=2^h*2*(c+3) := by
        rw [Nat.mul_assoc]; congr 1
      rw [he] at hd
      omega

private theorem power_le (h m : Nat) (hle : h≤m) : 2^h≤2^m :=
  Nat.pow_le_pow_right (by decide) hle

private theorem power_even {h : Nat} (hh : 0<h) (c : Nat) :
    (2^h*(c+3))%2=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤h by omega)
  rw [hj,Nat.pow_add,Nat.pow_one, Nat.mul_assoc]
  omega

/-- Exact relation for any source move producing a small second.
    The first coordinate is even, and is 2 mod4 when the second is 2. -/
theorem small_output_parity {a d R C : Nat} (hm : CounterMove a d R C)
    (hc : C=1∨C=2) : R%2=0 ∧ (C=2 → R%4=2) := by
  cases hm <;> omega

theorem small_source_parity {n r c R C : Nat} (hn : 0<n)
    (hr : SourceRun n r c R C) (hc : C=1∨C=2) :
    R%2=0 ∧ (C=2 → R%4=2) := by
  induction hr with
  | nil => omega
  | @cons n a d A D B C hm ht ih =>
    cases n with
    | zero => cases ht; exact small_output_parity hm hc
    | succ n => exact ih (by omega) hc

/-- If the previous small-second epoch has no Far letters before its
    boundary, the only possible feeder into the single-Far dangerous family
    starts with c=2 and has exactly 24k+21 High letters, then MiddleOdd. -/
theorem pure_high_feeder {k h r c R : Nat} {kind : ResetKind}
    (hc : c=1∨c=2) (hr2 : r%2=0) (hout : kind.second=1)
    (hdanger : 7*R+168*k+190=2^(24*k+27))
    (hepoch : Epoch (List.replicate h .high,kind) r c R) :
    kind=.middleOdd ∧ c=2 ∧ h=scaleExp k ∧
    7*r+210*k+240=51*2^scaleExp k := by
  rcases hepoch with ⟨a,d,hw,hr⟩
  have ⟨hd,hs⟩ := high_replicate_balances hw
  let m := scaleExp k
  let P := 2^m
  let V := 2^h*(c+3)
  have hV : V=d+3 := hd.symm
  have hP : 42*k+100<P := scale_large k
  have hpow : 2^(24*k+27)=64*P := by
    have he : 24*k+27=m+6 := by rfl
    rw [he,Nat.pow_add]
    change P*64=64*P
    exact Nat.mul_comm P 64
  rw [hpow] at hdanger
  have hlow : h≤m → 2^h≤P := fun hh => power_le h m hh
  have hhigh : m<h → 2*P≤2^h := by
    intro hh
    have hp := power_le (m+1) h (by omega)
    rw [Nat.pow_succ] at hp
    omega
  cases kind with
  | middleEven => simp [ResetKind.second] at hout
  | farTwo => simp [ResetKind.second] at hout
  | equal =>
    simp only [Reset] at hr
    have hlowV : 4*P<V := by omega
    have hhiV : V<5*P := by omega
    rcases hc with hc | hc
    · have hv : V=4*2^h := by dsimp [V]; rw [hc]; omega
      by_cases hh : h≤m
      · have hp:=hlow hh; omega
      · have hp:=hhigh (by omega); omega
    · have hv : V=5*2^h := by dsimp [V]; rw [hc]; omega
      by_cases hh : m≤h
      · have hp : P≤2^h := power_le m h hh
        omega
      · have hp := power_le (h+1) m (by omega)
        rw [Nat.pow_succ] at hp
        omega
  | farOne =>
    simp only [Reset] at hr
    have hlowV : 5*P<V := by omega
    have hhiV : V<8*P := by omega
    rcases hc with hc | hc
    · have hv : V=4*2^h := by dsimp [V]; rw [hc]; omega
      by_cases hh : h≤m
      · have hp:=hlow hh; omega
      · have hp:=hhigh (by omega); omega
    · have hv : V=5*2^h := by dsimp [V]; rw [hc]; omega
      by_cases hh : h≤m
      · have hp:=hlow hh; omega
      · have hp:=hhigh (by omega); omega
  | middleOdd =>
    simp only [Reset] at hr
    have ha : 7*a+42*k+58=16*P := by omega
    have ha2 : a%2=0 := by omega
    have hlowV : 2*P<V := by omega
    have hhiV : V<7*P := by omega
    have hm : m=24*k+21 := rfl
    have hmOdd : m%2=1 := by omega
    have hhpos : 0<h := by
      by_cases hz : h=0
      · have hv : V=c+3 := by simp [V,hz]
        omega
      · omega
    have hV2 : V%2=0 := power_even hhpos c
    have hch : (c+h)%2=1 := by omega
    rcases hc with hc | hc
    · have hv : V=4*2^h := by dsimp [V]; rw [hc]; omega
      have hh : h=m := by
        by_cases hlt : h<m
        · have hp := power_le (h+1) m (by omega)
          rw [Nat.pow_succ] at hp
          omega
        · by_cases hgt : m<h
          · have hp:=hhigh hgt; omega
          · omega
      omega
    · have hv : V=5*2^h := by dsimp [V]; rw [hc]; omega
      have hh : h=m := by
        by_cases hlt : h<m
        · by_cases hsmall : h+2≤m
          · have hp := power_le (h+2) m hsmall
            rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
            omega
          · omega
        · by_cases hgt : m<h
          · have hp:=hhigh hgt; omega
          · omega
      refine ⟨rfl,hc,hh,?_⟩
      rw [hh] at hv
      change V=5*P at hv
      change h=m at hh
      change 7*r+210*k+240=51*P
      omega

/-- In particular all even k are excluded for a root feeder whose final
    complete small-second epoch is High-only. This is an all-k restriction,
    not an exclusion of the full dangerous family. -/
theorem pure_high_feeder_root_odd {k h n r c R : Nat} {kind : ResetKind}
    (hn : 0<n) (hroot : SourceRun n 1 1 r c) (hc : c=1∨c=2)
    (hout : kind.second=1)
    (hdanger : 7*R+168*k+190=2^(24*k+27))
    (hepoch : Epoch (List.replicate h .high,kind) r c R) :
    k%2=1 ∧ kind=.middleOdd ∧ c=2 ∧ h=scaleExp k ∧
    7*r+210*k+240=51*2^scaleExp k := by
  have hp := small_source_parity hn hroot hc
  have ⟨hk,hc2,hh,he⟩ := pure_high_feeder hc hp.1 hout hdanger hepoch
  have hr4 := hp.2 hc2
  have hm : 2≤scaleExp k := by unfold scaleExp; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  have h4 : 2^scaleExp k%4=0 := by rw [hj,Nat.pow_add,show (2:Nat)^2=4 by decide]; omega
  exact ⟨by omega,hk,hc2,hh,he⟩

/-- Exact phase of the exponential scale modulo the previously certified
    source quotient. -/
theorem scale_mod384 (k : Nat) : 2^scaleExp k%384=128 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : scaleExp (k+1)=scaleExp k+24 := by unfold scaleExp; omega
    rw [he,Nat.pow_add,Nat.mul_mod,ih]

/-- The accepted mod-384 source graph's projection to the c=2 anchors.
    The graph-to-table lemma is supplied separately; this arithmetic module
    itself needs only membership in the projection. -/
def smallTwoResidues : List Nat :=
  [2,10,14,18,26,34,42,46,50,58,62,66,74,78,82,90,98,106,110,114,122,126,
   130,138,142,146,154,162,170,174,178,186,190,194,202,206,210,218,226,234,238,
   242,250,254,258,266,270,274,282,290,298,302,306,314,318,322,330,334,338,346,
   354,362,366,370,378,382]

def pureHighPhases : List Nat :=
  [1,5,9,13,15,17,21,23,25,29,31,33,37,41,45,47,49,53,55,57,61,63]

theorem phase_table : ∀ t : Fin 64,
    (2160-30*t.val)%384 ∈ smallTwoResidues → t.val∈pureHighPhases := by
  decide +kernel

theorem pure_high_feeder_mod64 {r k : Nat}
    (he : 7*r+210*k+240=51*2^scaleExp k)
    (hp : r%384∈smallTwoResidues) : k%64∈pureHighPhases := by
  have hscale := scale_mod384 k
  have hmod : (r+30*(k%64)+144)%384=0 := by omega
  have hrem : r%384=(2160-30*(k%64))%384 := by omega
  let t : Fin 64 := ⟨k%64,Nat.mod_lt _ (by decide)⟩
  rw [hrem] at hp
  exact phase_table t hp

#print axioms high_replicate_balances
#print axioms small_source_parity
#print axioms pure_high_feeder
#print axioms pure_high_feeder_root_odd
#print axioms pure_high_feeder_mod64
end BB6.Agent31F321ResetHistory
