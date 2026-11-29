import F0SiblingCover
import SweepPumping

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent14F0OneRE
open BB6Coverage BB6Coverage.Agent31Pump

def ctr : PartialMachine := FAR.fromCodes [7,24,11,13,14,21,3,16,12,11,19,17]
abbrev ones (n : Nat) : List Bool := List.replicate n true
abbrev O : List Bool := ones 3
abbrev Z : List Bool := [false, false, true]
abbrev P : List Bool := [false, false, true, true, false, true, true, true, true, true, true, true]
abbrev PB : List Bool := [false, false, true, true, false, true, false, false, true, true, true, true]
abbrev Q : List Bool := [true, true, false, true, true, true]
abbrev H : List Bool := [true]
abbrev F : List Bool := [true, false, true]
abbrev SA : List Bool := [false, false, true, false, false, true, true, false, false]
abbrev SB : List Bool := [false, true, false, false, false, false, true, true, false, false]
abbrev RA : List Bool := [true, false, false, false]
abbrev RE : List Bool := [true, true, false, false]
abbrev RB : List Bool := [false, false, true, true, false, false]
abbrev RC : List Bool := [false, true, true, false]
abbrev X : List Bool := [true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, true, true]

def A0 (L R : List Bool) : Z0 := ⟨5,P++L,RE++R⟩
def A1 (L R : List Bool) : Z0 := ⟨5,P++L,RA++R⟩
def B (L R : List Bool) : Z0 := ⟨5,PB++L,RB++R⟩
def C (L R : List Bool) : Z0 := ⟨3,P++L,RC++R⟩

def Reach (a b : Z0) : Prop := ∃ n, run0 ctr n a = some b

theorem reached {a b : Z0} {n : Nat} (h : run0 ctr n a = some b) : Reach a b := ⟨n,h⟩
theorem reach_refl (a : Z0) : Reach a a := ⟨0,rfl⟩
theorem reach_trans {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

-- All fixed transitions below are literal reductions with arbitrary untouched tails.
theorem cEnter (L R : List Bool) : run0 ctr 86 (C (Z++L) R) = some (A1 (O++L) R) := by rfl
theorem aEven (L R : List Bool) : run0 ctr 88 (A0 (Z++L) R) = some (A1 (O++L) R) := by rfl
theorem aEnter (L R : List Bool) : run0 ctr 31 (A1 L R) = some ⟨3,H++L,ones 6++SA++R⟩ := by rfl
theorem bEnter (L R : List Bool) : run0 ctr 33 (B L R) = some ⟨3,H++L,ones 7++SB++R⟩ := by rfl
theorem dMicro (L R : List Bool) : run0 ctr 9 ⟨3,H++O++L,R⟩ = some ⟨3,H++L,O++R⟩ := by rfl
theorem fMicro (L R : List Bool) : run0 ctr 3 ⟨5,F++L,O++R⟩ = some ⟨5,F++Z++L,R⟩ := by rfl
theorem dTurn (L R : List Bool) : run0 ctr 6 ⟨3,H++Z++L,ones 6++R⟩ = some ⟨5,F++O++L,ones 4++R⟩ := by rfl
theorem dOver (R : List Bool) : run0 ctr 26 ⟨3,H++Q,ones 6++R⟩ = some ⟨5,F++Q,ones 6++R⟩ := by rfl
theorem aFinish (L R : List Bool) : run0 ctr 44 ⟨5,F++Z++L,[true, false, false, true, false, false, true, true, false, false]++R⟩ = some (A0 L R) := by rfl
theorem bFinish (L R : List Bool) : run0 ctr 38 ⟨5,F++Z++L,[true, true, false, true, false, false, false, false, true, true, false, false]++R⟩ = some (B L R) := by rfl
theorem aOverFinish (L R : List Bool) : run0 ctr 45 ⟨5,F++Z++Z++L,[false, false, true, false, false, true, true, false, false]++R⟩ = some (B L R) := by rfl
theorem bOverFinish (L R : List Bool) : run0 ctr 52 ⟨5,F++Z++L,[true, false, true, false, false, false, false, true, true, false, false]++R⟩ = some (C L (false::R)) := by rfl

theorem repO (k : Nat) : rep O k = ones (3*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,List.replicate_append_replicate]
    congr 1
    omega

theorem ones_cat (n m : Nat) (R : List Bool) :
    ones n ++ (ones m ++ R) = ones (n+m) ++ R := by
  rw [← List.append_assoc,List.replicate_append_replicate]

theorem dscan (k n : Nat) (L R : List Bool) :
    run0 ctr (9*k) ⟨3,H++rep O k++L,ones n++R⟩ =
      some ⟨3,H++L,ones (3*k+n)++R⟩ := by
  have h := sweepL ctr 3 H [] O O 9 (by intro L R; simpa only [List.nil_append] using dMicro L R) k L (ones n++R)
  simp only [List.nil_append,List.append_assoc,repO,ones_cat] at h ⊢
  exact h

theorem fscan (k n : Nat) (L R : List Bool) :
    run0 ctr (3*k) ⟨5,F++L,ones (3*k+n)++R⟩ =
      some ⟨5,F++rep Z k++L,ones n++R⟩ := by
  have h := sweepR ctr 5 F [] O Z 3 (by intro L R; simpa only [List.nil_append] using fMicro L R) k L (ones n++R)
  simp only [List.nil_append,List.append_assoc,repO,ones_cat] at h ⊢
  exact h

theorem turnA (k : Nat) (L R : List Bool) :
    run0 ctr 6 ⟨3,H++Z++L,ones (3*k+6)++SA++R⟩ =
      some ⟨5,F++O++L,ones (3*(k+1)+1)++SA++R⟩ := by
  have h := dTurn L (ones (3*k)++SA++R)
  simp only [List.append_assoc,ones_cat] at h ⊢
  rw [show 6+3*k=3*k+6 by omega,show 4+3*k=3*(k+1)+1 by omega] at h
  exact h

theorem turnB (k : Nat) (L R : List Bool) :
    run0 ctr 6 ⟨3,H++Z++L,ones (3*k+7)++SB++R⟩ =
      some ⟨5,F++O++L,ones (3*(k+1)+2)++SB++R⟩ := by
  have h := dTurn L (ones (3*k+1)++SB++R)
  simp only [List.append_assoc,ones_cat] at h ⊢
  rw [show 6+(3*k+1)=3*k+7 by omega,show 4+(3*k+1)=3*(k+1)+2 by omega] at h
  exact h

theorem aCarry (k : Nat) (L R : List Bool) : Reach (A1 (rep O k++Z++L) R) (A0 (rep Z k++O++L) R) := by
  have h1 := aEnter (rep O k++Z++L) R
  have h2 := dscan k 6 (Z++L) (SA++R)
  have h3 := turnA k L R
  have h4 := fscan (k+1) 1 (O++L) (SA++R)
  have h5 := aFinish (rep Z k++O++L) R
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h1234 := join0 h123 h4
  simp only [List.append_assoc]
  exact reached (join0 h1234 (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5))

theorem bCarry (k : Nat) (L R : List Bool) : Reach (B (rep O k++Z++L) R) (B (rep Z k++O++L) R) := by
  have h1 := bEnter (rep O k++Z++L) R
  have h2 := dscan k 7 (Z++L) (SB++R)
  have h3 := turnB k L R
  have h4 := fscan (k+1) 2 (O++L) (SB++R)
  have h5 := bFinish (rep Z k++O++L) R
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h1234 := join0 h123 h4
  simp only [List.append_assoc]
  exact reached (join0 h1234 (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5))

theorem over (k n : Nat) (hn : 6 ≤ n) (R : List Bool) :
    run0 ctr 26 ⟨3,H++Q,ones (3*k+n)++R⟩ = some ⟨5,F++Q,ones (3*k+n)++R⟩ := by
  have h := dOver (ones (3*k+n-6)++R)
  simp only [List.append_assoc,ones_cat] at h
  rw [show 6+(3*k+n-6)=3*k+n by omega] at h
  exact h

theorem aOverflow (k : Nat) (R : List Bool) : Reach (A1 (rep O k++Q) R) (B (rep Z k++Q) R) := by
  have h1 := aEnter (rep O k++Q) R
  have h2 := dscan k 6 Q (SA++R)
  have h3 := over k 6 (by decide) (SA++R)
  have h4 := fscan (k+2) 0 Q (SA++R)
  have h5 := aOverFinish (rep Z k++Q) R
  rw [show 3*(k+2)+0=3*k+6 by omega] at h4
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  exact reached (join0 (join0 (join0 (join0 h1 h2) h3) h4) (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5))

theorem bOverflow (k : Nat) (R : List Bool) : Reach (B (rep O k++Q) R) (C (rep Z (k+1)++Q) (false::R)) := by
  have h1 := bEnter (rep O k++Q) R
  have h2 := dscan k 7 Q (SB++R)
  have h3 := over k 7 (by decide) (SB++R)
  have h4 := fscan (k+2) 1 Q (SB++R)
  have h5 := bOverFinish (rep Z (k+1)++Q) R
  rw [show 3*(k+2)+1=3*k+7 by omega] at h4
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  exact reached (join0 (join0 (join0 (join0 h1 h2) h3) h4) (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5))

theorem rep_end (W : List Bool) (n : Nat) (L : List Bool) : rep W n ++ (W++L) = rep W (n+1)++L := by
  rw [← List.append_assoc,rep_snoc]
  rfl

-- Binary counting by structural induction; no exponentially long replay.
theorem aCycle (n : Nat) (L R : List Bool) : Reach (A0 (rep Z (n+1)++L) R) (A1 (rep O (n+1)++L) R) := by
  induction n generalizing L with
  | zero => simpa only [rep,List.append_nil] using reached (aEven L R)
  | succ n ih =>
    have h1 := ih (Z++L)
    have h2 := aCarry (n+1) L R
    have h3 := ih (O++L)
    simp only [List.append_assoc] at h1 h2 h3
    have h := reach_trans (reach_trans h1 h2) h3
    simpa only [rep_end] using h

theorem aAfterFirst (n : Nat) (L R : List Bool) : Reach (A1 (O++rep Z n++L) R) (A1 (rep O (n+1)++L) R) := by
  induction n generalizing L with
  | zero => simpa only [rep,List.append_nil] using reach_refl (A1 (O++L) R)
  | succ n ih =>
    have h1 := ih (Z++L)
    have h2 := aCarry (n+1) L R
    have h3 := aCycle n (O++L) R
    simp only [List.append_assoc] at h1 h2 h3
    have h := reach_trans (reach_trans h1 h2) h3
    simpa only [List.append_assoc,rep_end] using h

theorem bCycle (n : Nat) (L R : List Bool) : Reach (B (rep Z n++L) R) (B (rep O n++L) R) := by
  induction n generalizing L with
  | zero => simpa only [rep,List.nil_append] using reach_refl (B L R)
  | succ n ih =>
    have h1 := ih (Z++L)
    have h2 := bCarry n L R
    have h3 := ih (O++L)
    simp only [List.append_assoc] at h1 h2 h3
    have h := reach_trans (reach_trans h1 h2) h3
    simpa only [rep_end] using h

theorem advance (n : Nat) (R : List Bool) : ∃ t, 0<t ∧ run0 ctr t (C (rep Z (n+1)++Q) R) = some (C (rep Z (n+2)++Q) (false::R)) := by
  have h1 := cEnter (rep Z n++Q) R
  have h2 := aAfterFirst n Q R
  have h3 := aOverflow (n+1) R
  have h4 := bCycle (n+1) Q R
  have h5 := bOverflow (n+1) R
  have h := reach_trans (reach_trans (reach_trans h2 h3) h4) h5
  obtain ⟨t,ht⟩ := h
  exact ⟨86+t,by omega,join0 (by simpa only [rep,List.append_assoc] using h1) (by simpa only [List.append_assoc] using ht)⟩

def family (n : Nat) : Z0 := C (rep Z (n+6)++Q) (rep [false] n++X)
theorem seed : run0 ctr 12429 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel

theorem growth (n : Nat) : ∃ t, 0<t ∧ run0 ctr t (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.cons_append,List.nil_append, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using advance (n+5) (rep [false] n++X)

noncomputable def cost (n : Nat) : Nat := Classical.choose (growth n)
theorem cost_spec (n : Nat) : 0 < cost n ∧ run0 ctr (cost n) (family n) = some (family (n+1)) :=
  Classical.choose_spec (growth n)
theorem never (m : Machine) (hm : compatible ctr m) : NeverHalts m :=
  never_of_growth ctr family 12429 cost seed (fun n => (cost_spec n).1) (fun n => (cost_spec n).2) m hm
open BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
theorem cover (bound : Nat) : Cover (WeightedBound bound) ctr :=
  .leaf _ (fun m hm => weighted_never bound m (never m hm))

#print axioms advance
#print axioms seed
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent14F0OneRE
