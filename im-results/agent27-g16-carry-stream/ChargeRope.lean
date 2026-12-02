import ChargeGrowth
import G16RopeKernel

namespace Agent27.G16.ChargeRope
open G16MassWords G16MassBridge G16MassRoot G16MassRope G16RopeKernel
open Agent27.G16.AppendCharge Agent27.G16.ChargeGrowth

theorem checked_run {w v : Word} {x y b : Nat} (h : Checked w x y b v) :
    G16MassWords.run x 0 (list w)=(y,b,list v) := h.sound

theorem checked_charge {w v : Word} {x b : Nat} (h : Checked w 0 x b v) :
    oneCharge (list w)=x+2*b := by
  unfold oneCharge
  rw [checked_run h]

/-- No safety test is needed for charge evaluation. Indexed syntax
keeps huge word denotations out of constructor unification. -/
inductive SingleCharge : Nat → Word → Nat → Prop
  | done : SingleCharge 0 none 0
  | step {d : Nat} {w v : Word} {x b A Q : Nat}
      (he : Checked w 0 x b v)
      (ht : SingleCharge d v A)
      (hQ : Q=x+2*b+2*A) : SingleCharge (d+1) w Q

theorem SingleCharge.sound {d : Nat} {w : Word} {A : Nat}
    (h : SingleCharge d w A) :
    liftN d (list w)=[] ∧ AppendCharge.weighted (charges d (list w))=A := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | step he ht hQ ih =>
    have hn := massNext_eval he.sound
    have hc := checked_charge he
    simp only [liftN,charges,AppendCharge.weighted,hn,hc,ih.1,ih.2]
    omega

/-- Both adjacent charges from only the shorter-prefix transfer DAG.
Even propagation uses a scalar extra centered mass, and after the
first odd append the two output words coalesce permanently. -/
inductive PairCharge : Nat → Word → Nat → Nat → Nat → Prop
  | even {d : Nat} {w v : Word} {x b a a' A L Q R : Nat}
      (he : Checked w 0 x b v)
      (hp : (a+x+2*b)%2=0)
      (ha : a'=(a+x+2*b)/2)
      (ht : PairCharge d v a' A L)
      (hQ : Q=x+2*b+2*A)
      (hR : R=(x+a)/2+2*L) :
      PairCharge (d+1) w a Q R
  | odd {d : Nat} {w v : Word} {x b a A Q R : Nat}
      (he : Checked w 0 x b v)
      (hp : (a+x+2*b)%2=1)
      (ha : 1≤a)
      (ht : SingleCharge d v A)
      (hQ : Q=x+2*b+2*A)
      (hR : 2*R=2*(x+2*b)+x+3*a+3+4*A) :
      PairCharge (d+1) w a Q R

theorem PairCharge.sound {d : Nat} {w : Word} {a A L : Nat}
    (h : PairCharge d w a A L) :
    liftN d (list w)=[] ∧
    liftN d (list w++[a+2])=[] ∧
    AppendCharge.weighted (charges d (list w))=A ∧
    AppendCharge.weighted (charges d (list w++[a+2]))=L := by
  induction h with
  | @even d w v x b a a' A L Q R he hp ha ht hQ hR ih =>
    have hn := massNext_eval he.sound
    have hc := checked_charge he
    have hpar : (a+oneCharge (list w))%2=0 := by rw [hc]; omega
    have hnext := massNext_append_centered (list w) a
    rw [if_pos hpar,hc,hn,←ha] at hnext
    have hce := append_charge_even (list w) a hpar
    rw [checked_run he] at hce
    simp only [Prod.fst] at hce
    simp only [liftN,charges,AppendCharge.weighted,hn,hc,hnext,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    omega
  | @odd d w v x b a A Q R he hp ha ht hQ hR =>
    have hn := massNext_eval he.sound
    have hc := checked_charge he
    have hpar : (a+oneCharge (list w))%2≠0 := by rw [hc]; omega
    have hnext := massNext_append_centered (list w) a
    rw [if_neg hpar,hn] at hnext
    have hco := append_charge_odd (list w) a ha hpar
    rw [hc,checked_run he] at hco
    simp only [Prod.fst] at hco
    have hs := ht.sound
    simp only [liftN,charges,AppendCharge.weighted,hn,hc,hnext,hs.1,hs.2]
    omega

theorem root_pair_charges {k d A L : Nat} {w : Word}
    (hr : RootCert w k) (hc : PairCharge d w 62 A L) :
    rootCharge k=A ∧ rootCharge (k+1)=L := by
  have hs := hc.sound
  rw [hr.sound] at hs
  have h1 := totalCharge_at_empty (rootPrefix k) d (good_minThree _ (rootPrefix_good k)) hs.1
  have h2 := totalCharge_at_empty (rootPrefix (k+1)) d (good_minThree _ (rootPrefix_good (k+1)))
    (by exact hs.2.1)
  exact ⟨h1.trans hs.2.2.1,h2.trans hs.2.2.2⟩

theorem all_k_power_gap_of_pair {k d A L m : Nat} {w : Word}
    (hr : RootCert w k) (hc : PairCharge d w 62 A L)
    (hl : 62+A<2^m) (hh : 2^m<62+L) :
    ∀ j,62+rootCharge j≠2^m := by
  obtain ⟨hA,hL⟩ := root_pair_charges hr hc
  apply root_target_gap k m
  · simpa [hA] using hl
  · simpa [hL] using hh

#print axioms SingleCharge.sound
#print axioms PairCharge.sound
#print axioms root_pair_charges
#print axioms all_k_power_gap_of_pair
end Agent27.G16.ChargeRope
