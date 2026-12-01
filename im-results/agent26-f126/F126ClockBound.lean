import F126Length
import F126OddWide

namespace BB6.Agent26F126ClockBound
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126SweepTransducer BB6.Agent26F126RightPass
open BB6.Agent26F126LeftPass BB6.Agent26F126Section
open BB6.Agent26F126Normalized BB6.Agent26F126Length
open BB6.Agent26F126OddWide

private theorem rep_len (P : List Bool) (k : Nat) :
    (rep P k).length=k*P.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,List.length_append,ih,Nat.succ_mul]; omega

@[simp] private theorem pairs_len (n : Nat) : (rep pair n).length=2*n := by
  simp [rep_len,pair]
  omega

/-- Charging two extra units for each newly produced buffer atom still
    leaves the left clock bounded by four times the input length. -/
theorem left_clock_bound {m : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass m L ns phase base buf) :
    ∃ t, run0 p t (leftConf m L ns) = some (conf phase buf base) ∧
      t+2*buf.length ≤ 4*L.length+2*ns.length+14 := by
  induction h with
  | aTurn L n ns =>
    refine ⟨14,?_,?_⟩
    · obtain ⟨t,ht⟩ := BB6.Agent26F126LeftPass.sound (.aTurn L n ns)
      have hb : buffer ((n+1)::ns)=true::buffer (n::ns) := by cases ns <;> rfl
      simpa [leftConf,frame,conf,hb] using A4_turn L (buffer (n::ns))
    · simp [zero4]; omega
  | fTurn L ns =>
    exact ⟨8,F4_turn L (buffer ns),by simp [zero4]; omega⟩
  | aBlank n ns =>
    refine ⟨14,?_,by simp⟩
    have hb : buffer ((n+1)::ns)=true::buffer (n::ns) := by cases ns <;> rfl
    simpa [leftConf,frame,conf,hb] using Ablank_turn (buffer (n::ns))
  | fBlank ns => exact ⟨8,Fblank_turn (buffer ns),by simp; omega⟩
  | fOne L ns =>
    exact ⟨8,F1_turn L (buffer ns),by simp; omega⟩
  | step g k odd L n ns phase out buf h ih =>
    obtain ⟨t,ht,hb⟩ := ih
    refine ⟨g.cost+8*k+(if odd then 1 else 0)+t,
      join0 (cross_exact g k odd L n ns) ht,?_⟩
    cases g <;> cases odd <;>
      simp [Gap.cost,Gap.prefix,Gap.extra] at hb ⊢ <;> omega

/-- The alternating right costs give a sharp uniform linear bound. -/
theorem right_clock_bound (ns : List Nat) :
    rightClock false ns ≤ mass ns+2*ns.length+1 ∧
    rightClock true ns ≤ mass ns+2*ns.length+3 := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    simp [rightClock,mass]
    omega

/-- A successful ordinary section needs at most 5|w|+22 primitive moves.
    This is independent of the number of short gaps crossed. -/
theorem section_clock_bound {w out : List Bool} (h : Section w out) :
    ∃ t, 0<t ∧ t≤5*w.length+22 ∧
      run0 p t (rightBlank w) = some (rightBlank out) := by
  cases h with
  | even k L phase base out buf hl hr =>
    obtain ⟨t,ht,hb⟩ := left_clock_bound hl
    have hacc := left_account hl
    have hrb := right_clock_bound buf
    have h0 := start_even k L
    have hp : one3++rep pair k=ones (2*k+3) := by
      have hpair (j : Nat) : rep pair j=ones (2*j) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [rep,ih,show 2*(j+1)=2*j+2 by omega]
          rfl
      rw [hpair]
      rfl
    rw [hp] at h0
    refine ⟨9+8*k+t+rightClock phase buf,by omega,?_,
      join0 (join0 h0 ht) (right_exact hr)⟩
    cases phase <;> simp [mass,bit,one4] at hacc hb hrb ⊢ <;> omega
  | odd k L phase base out buf hl hr =>
    obtain ⟨t,ht,hb⟩ := left_clock_bound hl
    have hacc := left_account hl
    have hrb := right_clock_bound buf
    have hp : one3++rep pair k=ones (2*k+3) := by
      have hpair (j : Nat) : rep pair j=ones (2*j) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [rep,ih,show 2*(j+1)=2*j+2 by omega]
          rfl
      rw [hpair]
      rfl
    have h0 : run0 p (8+8*k) (rightBlank (one3++rep pair k++L)) =
        some (leftConf true L [2*k+3]) := by
      change _ = some (frameF L (ones (2*k+3)))
      rw [←hp]
      exact start_odd k L
    refine ⟨8+8*k+t+rightClock phase buf,by omega,?_,
      join0 (join0 h0 ht) (right_exact hr)⟩
    cases phase <;> simp [mass,bit,one3] at hacc hb hrb ⊢ <;> omega

private theorem sq_linear (a b q : Nat) :
    (a*q+b)*(a*q+b)=a*a*(q*q)+a*b*q+a*b*q+b*b := by
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

/-- The normalization cost is paid for by a square-head potential,
    including the full 151-step reset rather than only the even batch. -/
theorem reset_clock_bound (n : Nat) (tail : List Bool) (y : Nat)
    (hn : 10≤n) (hy : y≤n+1) :
    151+BB6.Agent26F126EvenBatch.clock 8 ((n-10)/4)+y*y ≤
      lead (resetOut n tail)*lead (resetOut n tail) := by
  let q := (n-10)/4
  have hh : y≤4*q+14 := by dsimp [q]; omega
  have hlead : 20+6*q≤lead (resetOut n tail) := by
    unfold resetOut
    have help (k : Nat) (L : List Bool) :
        2*k≤lead (rep pair k++L) := by
      induction k with
      | zero => omega
      | succ k ih =>
        change 2*(k+1)≤lead (true::true::(rep pair k++L))
        simp only [lead]
        omega
    simp only [List.append_assoc]
    change 20+6*q≤lead (true::true::true::true::(rep pair (8+3*((n-10)/4))++_))
    simp only [lead]
    have H := help (8+3*((n-10)/4)) (zeros ((n-10)%4)++true::tail)
    dsimp [q] at *
    omega
  have ha := Nat.mul_le_mul hh hh
  have hb := Nat.mul_le_mul hlead hlead
  change 151+BB6.Agent26F126EvenBatch.clock 8 q+y*y ≤ _
  rw [BB6.Agent26F126EvenBatch.clock_closed]
  have hc : 15*q*(q-1)≤15*q*q := Nat.mul_le_mul_left (15*q) (by omega)
  rw [Nat.mul_assoc] at hc
  rw [show 20+6*q=6*q+20 by omega] at hb
  rw [sq_linear] at ha hb
  simp only [Nat.reduceMul] at ha hb
  omega

/-- On the authentic indexed orbit the ordinary part of each next return
    has a linear head-size bound, even though its actual tape grows rapidly. -/
theorem ordinary_on_orbit {i : Nat} {w out : List Bool}
    (h : OddReach i w) (hs : Section w out) :
    ∃ t, 0<t ∧ t≤30*lead w ∧
      run0 p t (rightBlank w) = some (rightBlank out) := by
  obtain ⟨t,ht,htb,hr⟩ := section_clock_bound hs
  have hg := reach_growth h.toReach
  have hl := reach_length h
  exact ⟨t,ht,by omega,hr⟩

private theorem growth_square (a b : Nat) (h : a+2≤b) :
    30*a+8*(a*a)≤8*(b*b) := by
  have hh := Nat.mul_le_mul h h
  rw [show a+2=1*a+2 by omega,sq_linear] at hh
  simp only [Nat.one_mul,Nat.reduceMul] at hh
  omega

/-- A single potential controls the cumulative primitive time along every
    completed normalized root prefix. This is a finite-prefix theorem,
    not an assertion that the next section always exists. -/
theorem normalized_clock_bound {i : Nat} {w v : List Bool}
    (h : OddReach i w) (hs : OddNormalized w v) :
    ∃ t, 0<t ∧ t+9*(lead w*lead w)≤9*(lead v*lead v) ∧
      run0 p t (rightBlank w) = some (rightBlank v) := by
  have hg := reach_growth h.toReach
  have hinc := normalized_growth hs.toNormalized (by omega)
  have hp := growth_square (lead w) (lead v) hinc
  have hm := Nat.mul_le_mul (show lead w≤lead v by omega) (show lead w≤lead v by omega)
  cases hs with
  | direct out hsec hlead =>
    obtain ⟨t,ht,htb,hr⟩ := ordinary_on_orbit h hsec
    exact ⟨t,ht,by omega,hr⟩
  | reset out n tail hsec hn hn10 ho he =>
    obtain ⟨t,ht,htb,hr⟩ := ordinary_on_orbit h hsec
    rw [he] at hr
    have hreset := reset_clock_bound n tail (lead w) hn10 hn
    refine ⟨t+(151+BB6.Agent26F126EvenBatch.clock 8 ((n-10)/4)),by omega,?_,
      join0 hr (reset_sound n tail hn10)⟩
    omega

theorem reach_clock_bound {i : Nat} {w : List Bool} (h : OddReach i w) :
    ∃ t, t+3226≤9*(lead w*lead w) ∧
      run0 p t ⟨0,[],[]⟩ = some (rightBlank w) := by
  induction h with
  | root => exact ⟨374,by decide,root20_live⟩
  | step h hs ih =>
    obtain ⟨t,ht,hr⟩ := ih
    obtain ⟨u,hu,hub,hur⟩ := normalized_clock_bound h hs
    exact ⟨t+u,by omega,join0 hr hur⟩

#print axioms left_clock_bound
#print axioms right_clock_bound
#print axioms section_clock_bound
#print axioms reset_clock_bound
#print axioms ordinary_on_orbit
#print axioms normalized_clock_bound
#print axioms reach_clock_bound
end BB6.Agent26F126ClockBound
