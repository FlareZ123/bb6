import AnchorAffineChart
import Lean.Elab.Tactic.Omega

/-! Source-guarded reset-history separation for F321.  The existing affine
chart is reused; no assumption of eventual reset or nonhalting is made. -/
namespace BB6.Agent31F321ResetHistory
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart

/-- Number of initial High letters. -/
def leadingHigh : List Letter → Nat
  | .high::w => 1 + leadingHigh w
  | _ => 0

/-- At positive slope, every later H/F move adds at most twice the
    increase of the slope to the affine rank offset. -/
theorem positive_slope_budget (q : Chart) (w : List Letter) (hm : 0<q.m) :
    q.e + 2*((endChart q w).m:Int) ≥ (endChart q w).e + 2*(q.m:Int) := by
  induction w generalizing q with
  | nil => simp [endChart]
  | cons z w ih =>
    have hpos : 0<(q.next z).m := by
      cases z <;> simp [Chart.next,Chart.high,Chart.far] <;> omega
    have ht := ih (q.next z) hpos
    cases z <;> simp only [endChart,Chart.next,Chart.high,Chart.far] at ht ⊢ <;> omega

/-- Starting at slope zero, the only offset not paid by twice the slope
    is the leading High block. -/
theorem zero_slope_budget (q : Chart) (w : List Letter) (hm : q.m=0) :
    (endChart q w).e ≤ q.e + (leadingHigh w:Int) + 2*((endChart q w).m:Int) := by
  induction w generalizing q with
  | nil => simp [endChart,leadingHigh,hm]
  | cons z w ih =>
    cases z with
    | high =>
      have h0 : q.high.m=0 := by simp [Chart.high,hm]
      have ht := ih q.high h0
      simp only [endChart,Chart.next,leadingHigh,Chart.high] at ht ⊢
      omega
    | far =>
      have hpos : 0<q.far.m := by simp [Chart.far]
      have ht := positive_slope_budget q.far w hpos
      simp only [endChart,Chart.next,leadingHigh,Chart.far] at ht ⊢
      omega

/-- On a legal source High prefix, the second coordinate grows at least
    by its original value plus three each step. This proof does not need
    a logarithm or an exponential bound. -/
theorem leading_high_linear {w : List Letter} {a d A D : Nat}
    (hw : Run w a d A D) : (d+2)*leadingHigh w ≤ a := by
  induction hw with
  | nil => simp [leadingHigh]
  | @high w a d A D hg ht ih =>
    simp only [leadingHigh,Nat.mul_add,Nat.mul_one]
    have hle : d+2 ≤ 2*d+3+2 := by omega
    have hmul := Nat.mul_le_mul_right (leadingHigh w) hle
    omega
  | far _ _ _ _ => simp [leadingHigh]

/-- Reset kind is part of the history; the next small second is fixed.
    A Far output of 1 or 2 is deliberately included as a small-second
    boundary, even though it is not a Middle/Equal reset. -/
inductive ResetKind where
  | equal | middleOdd | middleEven | farOne | farTwo
  deriving DecidableEq, Repr

def ResetKind.second : ResetKind → Nat
  | .equal | .middleOdd | .farOne => 1
  | .middleEven | .farTwo => 2

def Reset : ResetKind → Nat → Nat → Nat → Prop
  | .equal, a,d,R => a=d ∧ R=2*a+4
  | .middleOdd, a,d,R => a<d ∧ d<3*a+1 ∧ (d-a)%2=1 ∧ R=4*a+6
  | .middleEven, a,d,R => a<d ∧ d<3*a+1 ∧ (d-a)%2=0 ∧ R=4*a+6
  | .farOne, a,d,R => d=3*a+1 ∧ R=4*a+6
  | .farTwo, a,d,R => d=3*a+2 ∧ R=4*a+6

theorem reset_source {k a d R} (h : Reset k a d R) : CounterMove a d R k.second := by
  cases k with
  | equal =>
    rcases h with ⟨rfl,rfl⟩
    exact CounterMove.equal _
  | middleOdd =>
    rcases h with ⟨ha,hd,hp,rfl⟩
    exact CounterMove.middleOdd _ _ ha hd hp
  | middleEven =>
    rcases h with ⟨ha,hd,hp,rfl⟩
    exact CounterMove.middleEven _ _ ha hd hp
  | farOne =>
    rcases h with ⟨rfl,rfl⟩
    have hm := CounterMove.far a (3*a+1) (by omega) (by omega)
    have he : 3*a+1-3*a=1 := by omega
    rw [he] at hm
    exact hm
  | farTwo =>
    rcases h with ⟨rfl,rfl⟩
    have hm := CounterMove.far a (3*a+2) (by omega) (by omega)
    have he : 3*a+2-3*a=2 := by omega
    rw [he] at hm
    exact hm

theorem reset_second_small (k : ResetKind) : k.second=1 ∨ k.second=2 := by
  cases k <;> decide

/-- A history records a common chronological H/F word and boundary kind. -/
abbrev EpochCode := List Letter × ResetKind

def Epoch (code : EpochCode) (r c R : Nat) : Prop :=
  ∃ a d, Run code.1 r c a d ∧ Reset code.2 a d R

inductive History : List EpochCode → Nat → Nat → Nat → Nat → Prop where
  | nil (r c : Nat) : History [] r c r c
  | cons {z zs r c R S C} : Epoch z r c R →
      History zs R z.2.second S C → History (z::zs) r c S C

/-- The chart's slope depends on the word, not the initial second counter. -/
def gain (code : EpochCode) (c : Nat) : Nat :=
  4*((endChart (Chart.anchor c) code.1).m+1)

def historyGain : List EpochCode → Nat → Nat
  | [], _ => 1
  | z::zs,c => gain z c * historyGain zs z.2.second

theorem gain_pos (z : EpochCode) (c : Nat) : 0<gain z c := by
  unfold gain; omega

theorem historyGain_pos (zs : List EpochCode) (c : Nat) : 0<historyGain zs c := by
  induction zs generalizing c with
  | nil => simp [historyGain]
  | cons z zs ih => exact Nat.mul_pos (gain_pos z c) (ih z.2.second)

/-- Ordered distinct input anchors retain their order after a common epoch,
    and the boundary must be Middle. Equal and Far-to-small are singleton
    branches of the common chart. -/
theorem epoch_gap {z : EpochCode} {r s c R S : Nat}
    (hlt : r<s) (hr : Epoch z r c R) (hs : Epoch z s c S) :
    R<S ∧ S-R=gain z c*(s-r) ∧
    (z.2=.middleOdd ∨ z.2=.middleEven) := by
  rcases hr with ⟨a,d,hw,ha⟩
  rcases hs with ⟨A,D,hW,hA⟩
  let q := endChart (Chart.anchor c) z.1
  have hrep : Rep q r a d := (run_chart (anchor_rep r c) hw).2
  have hRep : Rep q s A D := (run_chart (anchor_rep s c) hW).2
  unfold Rep Chart.x Chart.v at hrep hRep
  have hmul := Int.mul_nonneg (Int.natCast_nonneg q.m) (show 0≤(s:Int)-(r:Int) by omega)
  rw [Int.mul_sub] at hmul
  have hg : 0 < (s:Int)-(r:Int)+(q.m:Int)*(s:Int)-(q.m:Int)*(r:Int) := by omega
  have hfirst : (A:Int)-(a:Int) = ((q.m:Int)+1)*((s:Int)-(r:Int)) := by
    rw [Int.add_mul,Int.one_mul,Int.mul_sub]
    omega
  have hsecond : (D:Int)-(d:Int) = -(q.m:Int)*((s:Int)-(r:Int)) := by
    rw [Int.neg_mul,Int.mul_sub]; omega
  have hgain : (gain z c:Int) = 4*((q.m:Int)+1) := by simp [gain,q]
  have hdiff : (gain z c:Int)*((s:Int)-(r:Int)) = 4*((A:Int)-(a:Int)) := by
    rw [hgain,Int.mul_assoc,←hfirst]
  rcases z with ⟨w,k⟩
  cases k with
  | equal => simp [Reset] at ha hA; omega
  | farOne => simp [Reset] at ha hA; omega
  | farTwo => simp [Reset] at ha hA; omega
  | middleOdd =>
    simp [Reset] at ha hA
    have hlt' : R<S := by omega
    refine ⟨hlt',?_,Or.inl rfl⟩
    have hn : (S:Int)-(R:Int) = (gain (w,.middleOdd) c:Int)*((s:Int)-(r:Int)) := by omega
    have hi : ((S-R:Nat):Int) = (S:Int)-(R:Int) := by omega
    have hj : ((s-r:Nat):Int) = (s:Int)-(r:Int) := by omega
    rw [←hi,←hj,←Int.natCast_mul] at hn
    exact Int.ofNat_inj.mp hn
  | middleEven =>
    simp [Reset] at ha hA
    have hlt' : R<S := by omega
    refine ⟨hlt',?_,Or.inr rfl⟩
    have hn : (S:Int)-(R:Int) = (gain (w,.middleEven) c:Int)*((s:Int)-(r:Int)) := by omega
    have hi : ((S-R:Nat):Int) = (S:Int)-(R:Int) := by omega
    have hj : ((s-r:Nat):Int) = (s:Int)-(r:Int) := by omega
    rw [←hi,←hj,←Int.natCast_mul] at hn
    exact Int.ofNat_inj.mp hn

/-- Uniform relative growth bound, including arbitrarily long H/F words.
    The offset potential s+6 avoids any minimum-anchor-size hypothesis. -/
theorem epoch_potential {z : EpochCode} {s c S : Nat}
    (hc : c=1 ∨ c=2) (hs : Epoch z s c S)
    (hk : z.2=.middleOdd ∨ z.2=.middleEven) :
    3*(S+6) ≤ 2*gain z c*(s+6) := by
  rcases hs with ⟨A,D,hw,hreset⟩
  let q := endChart (Chart.anchor c) z.1
  have hrep : Rep q s A D := (run_chart (anchor_rep s c) hw).2
  have hb := zero_slope_budget (Chart.anchor c) z.1 (by rfl)
  change q.e ≤ (c:Int)+5+(leadingHigh z.1:Int)+2*(q.m:Int) at hb
  have hh := leading_high_linear hw
  have h3 : 3*leadingHigh z.1≤s := by
    have hle : 3≤c+2 := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hh
  unfold Rep Chart.x at hrep
  have hm : A<D ∧ S=4*A+6 := by
    rcases hk with hk | hk <;> rw [hk] at hreset <;> exact ⟨hreset.1,hreset.2.2.2⟩
  have hbound : 3*(S+6) ≤ 8*s+12*q.m+42 := by omega
  have hmul : 12*q.m ≤ 8*q.m*(s+6) := by
    have hle : 12≤8*(s+6) := by omega
    have h := Nat.mul_le_mul_left q.m hle
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have he : 2*gain z c*(s+6) = 8*s+48+8*q.m*(s+6) := by
    unfold gain
    change 2*(4*(q.m+1))*(s+6) = _
    rw [←Nat.mul_assoc 2 4,show (2:Nat)*4=8 by decide]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega
  rw [he]
  omega

/-- A complete common reset history multiplies the absolute gap by the
    exact product of its affine slopes while normalized size grows slower. -/
theorem history_separation {zs : List EpochCode} {r s c R S C C' : Nat}
    (hc : c=1 ∨ c=2) (hlt : r<s)
    (hr : History zs r c R C) (hs : History zs s c S C') :
    R<S ∧ S-R=historyGain zs c*(s-r) ∧
    3^zs.length*(S+6) ≤ 2^zs.length*historyGain zs c*(s+6) := by
  induction hr generalizing s S C' with
  | nil r c =>
    cases hs
    simp [historyGain,hlt]
  | @cons z zs r c R U C he ht ih =>
    cases hs with
    | @cons _ _ _ _ S V C' he' ht' =>
      have ⟨hgap,heq,hk⟩ := epoch_gap hlt he he'
      have hp := epoch_potential hc he' hk
      have ⟨hfinal,hprod,hpot⟩ := ih (reset_second_small z.2) hgap ht'
      refine ⟨hfinal,?_,?_⟩
      · simp only [historyGain]
        rw [hprod,heq]
        ac_rfl
      · simp only [List.length_cons,Nat.pow_succ,historyGain]
        have hleft := Nat.mul_le_mul_left 3 hpot
        have hright := Nat.mul_le_mul_left (2^zs.length*historyGain zs z.2.second) hp
        have hleft' := hleft
        rw [show 3*(2^zs.length*historyGain zs z.2.second*(S+6)) = (2^zs.length*historyGain zs z.2.second)*(3*(S+6)) by ac_rfl] at hleft'
        have hright' : (2^zs.length*historyGain zs z.2.second)*(3*(S+6)) ≤
             2^zs.length*2*(gain z c*historyGain zs z.2.second)*(s+6) := by
          simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hright
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.le_trans hleft' hright'

/-- A necessary condition independent of the final counters and the lengths
    of the intervening H/F words. -/
theorem common_history_bound {zs : List EpochCode} {r s c R S C C' : Nat}
    (hc : c=1 ∨ c=2) (hlt : r<s)
    (hr : History zs r c R C) (hs : History zs s c S C') :
    3^zs.length*(s-r) < 2^zs.length*(s+6) := by
  have ⟨ho,he,hp⟩ := history_separation hc hlt hr hs
  have hpos : 0<3^zs.length := Nat.pow_pos (by decide)
  have hstrict := Nat.mul_lt_mul_of_pos_left (show S-R<S+6 by omega) hpos
  rw [he] at hstrict
  have ht := Nat.lt_of_lt_of_le hstrict hp
  have hcancel : historyGain zs c*(3^zs.length*(s-r)) < historyGain zs c*(2^zs.length*(s+6)) := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ht
  exact Nat.lt_of_mul_lt_mul_left hcancel

/-- At any dyadic scale, a common history of 2k or more complete boundaries
    uniquely identifies its starting anchor. No bound on word lengths. -/
theorem history_unique {zs : List EpochCode} {r s c R S C C' k : Nat}
    (hc : c=1 ∨ c=2) (hrN : r+6≤2^k) (hsN : s+6≤2^k)
    (hlen : 2*k≤zs.length)
    (hr : History zs r c R C) (hs : History zs s c S C') : r=s := by
  by_cases hlt : r<s
  · have h := common_history_bound hc hlt hr hs
    have hp : 3^zs.length ≤ 3^zs.length*(s-r) := by
      have h1 : 1≤s-r := by omega
      simpa using Nat.mul_le_mul_left (3^zs.length) h1
    have hq := Nat.mul_le_mul_left (2^zs.length) hsN
    have hcontra : 2^zs.length*2^k ≤ 3^zs.length := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hlen
      rw [hj,Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
      have h8 : (8:Nat)^k≤9^k := Nat.pow_le_pow_left (by decide) _
      have hj2 : 2^j≤3^j := Nat.pow_le_pow_left (by decide) _
      have hh := Nat.mul_le_mul h8 hj2
      rw [show (2:Nat)^2=4 by decide,show (3:Nat)^2=9 by decide]
      have hx : 4^k*2^j*2^k=8^k*2^j := by
        rw [Nat.mul_assoc,Nat.mul_comm (2^j),←Nat.mul_assoc,←Nat.mul_pow]
      rw [hx]
      exact hh
    omega
  · by_cases hgt : s<r
    · have h := common_history_bound hc hgt hs hr
      have hp : 3^zs.length ≤ 3^zs.length*(r-s) := by
        have h1 : 1≤r-s := by omega
        simpa using Nat.mul_le_mul_left (3^zs.length) h1
      have hq := Nat.mul_le_mul_left (2^zs.length) hrN
      have hcontra : 2^zs.length*2^k ≤ 3^zs.length := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hlen
        rw [hj,Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
        have h8 : (8:Nat)^k≤9^k := Nat.pow_le_pow_left (by decide) _
        have hj2 : 2^j≤3^j := Nat.pow_le_pow_left (by decide) _
        have hh := Nat.mul_le_mul h8 hj2
        rw [show (2:Nat)^2=4 by decide,show (3:Nat)^2=9 by decide]
        have hx : 4^k*2^j*2^k=8^k*2^j := by
          rw [Nat.mul_assoc,Nat.mul_comm (2^j),←Nat.mul_assoc,←Nat.mul_pow]
        rw [hx]
        exact hh
      omega
    · omega

#print axioms positive_slope_budget
#print axioms zero_slope_budget
#print axioms leading_high_linear
#print axioms reset_source
#print axioms epoch_gap
#print axioms epoch_potential
#print axioms history_separation
#print axioms common_history_bound
#print axioms history_unique
end BB6.Agent31F321ResetHistory
