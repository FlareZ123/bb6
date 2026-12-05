import ZeroLFPair
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace BB6.Agent50ZeroLFRecursion
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50ZeroLFPair

abbrev J : List Bool := [true,true,true]
abbrev W (g : Nat) : List Bool := Z g ++ I
abbrev P : List Bool := [false,true,true,true,true]
abbrev Q : List Bool := [false,false,true,true,true,true]
abbrev U (k : Nat) : List Bool := rep P k
abbrev M := table false

theorem oAdd (a b : Nat) : O (a+b) = O a++O b := repAdd [true] a b
theorem zAdd (a b : Nat) : Z (a+b) = Z a++Z b := repAdd [false] a b
theorem uAdd (a b : Nat) : U (a+b) = U a++U b := repAdd P a b
theorem uSucc (k : Nat) : U (k+1) = P++U k := rfl
theorem uSnoc (k : Nat) : U (k+1) = U k++P := (uAdd k 1).trans (by rfl)
theorem zSucc (n : Nat) : Z (n+1) = false::Z n := rfl
theorem zerosComm (a b : Nat) : Z a++Z b = Z b++Z a := by
  rw [← zAdd,← zAdd,Nat.add_comm]
theorem oFour (n : Nat) : O (n+4) = I++O n := by
  rw [show n+4=4+n by omega,oAdd]; rfl

/-- Literal finite transitions for arbitrary untouched suffixes. -/
theorem leftP (L R : List Bool) :
    run0 M 15 (A (J++P++L) (H++R)) =
      some (A (J++L) (H++P++R)) := rfl
theorem leftLarge (L R : List Bool) :
    run0 M 11 (A (J++[false,false,false]++L) (H++R)) =
      some (A (false::L) (H++P++R)) := rfl
theorem leftBlank (R : List Bool) :
    run0 M 11 (A J (H++R)) = some (A [] (H++P++R)) := rfl
theorem leftQ5 (L R : List Bool) :
    run0 M 49 (A (J++Q++Z 5++L) (H++R)) =
      some (A (J++L) (H++O 6++P++R)) := rfl
theorem leftQ5I (L R : List Bool) :
    run0 M 69 (A (J++Q++W 5++L) (H++R)) =
      some (A (J++L) (H++O 10++P++R)) := rfl
theorem leftQ5II (L R : List Bool) :
    run0 M 89 (A (J++Q++W 5++I++L) (H++R)) =
      some (A (J++L) (H++O 14++P++R)) := rfl
theorem startRight (L : List Bool) :
    run0 M 18 (A (false::L) H) = some (A (J++L) H) := rfl
theorem padLeft (n : Nat) (R : List Bool) :
    run0 M (n+1) (A [] R) = run0 M (n+1) (A [false] R) := rfl
theorem pushP (L R : List Bool) :
    run0 M 13 (A (false::L) (H++I++false::R)) =
      some (A (false::(P++L)) (H++R)) := push false 1 L R

/-- A positive block of P is [0], then k copies of I0, then I. -/
theorem U_succ_split (k : Nat) :
    U (k+1) = [false]++rep (I++[false]) k++I := by
  have h := congrArg (fun x => x++I) (rotate false I k)
  change ([false]++rep (I++[false]) k)++I = (U k++[false])++I at h
  calc
    U (k+1) = U k++P := uSnoc k
    _ = (U k++[false])++I := by rw [List.append_assoc]; rfl
    _ = _ := h.symm

theorem rightLast (n : Nat) (L R : List Bool) :
    run0 M (n+13) (A (false::L) (H++I++O n++false::R)) =
      some (A (false::(Z n++P++L)) (H++R)) := by
  have h := push false (n+1) L R
  rw [show n+1+3=n+4 by omega,oFour,show n+1+12=n+13 by omega,
    show n+1+1=(n+1)+1 by rfl,zSucc,zAdd] at h
  rw [show Z 1 = [false] by rfl] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil]
    using h

/-- Sweep right through k ordinary blocks and a final extended run. -/
theorem rightBlocks (k n : Nat) (L R : List Bool) :
    run0 M (13*k+(n+13))
      (A (false::L) (H++rep (I++[false]) k++I++O n++false::R)) =
      some (A (false::(Z n++U (k+1)++L)) (H++R)) := by
  induction k generalizing L with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,rep,List.nil_append,List.append_nil] using rightLast n L R
  | succ k ih =>
    have h0 := pushP L (rep (I++[false]) k++I++O n++false::R)
    have h1 := ih (P++L)
    have h := join0 h0 h1
    rw [show 13*(k+1)+(n+13)=13+(13*k+(n+13)) by omega,
      uSnoc (k+1)]
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

/-- Sweep right through k+1 plain I-runs to the true right end. -/
theorem finishBlocks (k : Nat) (L : List Bool) :
    run0 M (13*(k+1))
      (A (false::L) (H++I++U k)) =
      some (A (Q++U k++L) H) := by
  induction k generalizing L with
  | zero =>
    change run0 M 13 (A (false::L) (H++I++[])) = some (A (Q++[]++L) H)
    rw [List.append_nil,List.append_nil]
    exact pushEnd false 1 L
  | succ k ih =>
    have h0 := pushP L (I++U k)
    have h1 := ih (P++L)
    have h := join0 h0 h1
    rw [show 13*(k+1+1)=13+13*(k+1) by omega]
    have he : U (k+1) = false::(I++U k) := rfl
    have hl : Q++U (k+1)++L = Q++U k++(P++L) := by
      rw [uSnoc]; simp only [List.append_assoc]
    rw [hl,he]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

/-- A context-uniform left scan and extensible right return.
    Extending the final emitted one-run by n adds n leading zeros
    and exactly n primitive steps. -/
def Scan (s t : List Bool) : Prop :=
  ∃ (a b : Nat) (l w : List Bool),
    (∀ R, run0 M a (A (J++s) (H++R)) =
      some (A l (H++w++R))) ∧
    (∀ n R, run0 M (b+n) (A l (H++w++O n++false::R)) =
      some (A (false::(Z n++t)) (H++R)))

theorem rightAfter (n : Nat) (L R : List Bool) :
    run0 M (18+n) (A (false::L) (H++P++O n++false::R)) =
      some (A (false::(Z n++Q++L)) (H++R)) := by
  have h := pushAfterZero false n L R
  rw [oFour,show n+18=18+n by omega,show n+3=(n+2)+1 by omega,zSucc,zAdd] at h
  rw [show Z 2 = [false,false] by rfl] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem scanLarge (g : Nat) (L : List Bool) :
    Scan (Z (g+3)++L) (Q++Z g++L) := by
  refine ⟨11,18,false::(Z g++L),P,?_,?_⟩
  · intro R
    have hz : Z (g+3) = [false,false,false]++Z g := by
      rw [show g+3=3+g by omega,zAdd]; rfl
    rw [hz]
    simpa only [List.append_assoc] using leftLarge (Z g++L) R
  · intro n R
    simpa only [List.append_assoc] using rightAfter n (Z g++L) R

theorem scanNil : Scan [] Q := by
  refine ⟨11,18,[],P,?_,?_⟩
  · intro R
    simpa only [List.append_nil] using leftBlank R
  · intro n R
    have he := padLeft (17+n) (H++P++O n++false::R)
    rw [show 17+n+1=18+n by omega] at he
    rw [he]
    simpa only [List.append_nil] using rightAfter n [] R

/-- Transport a scan across any certified left prefix.  Its output adds e
    ones to the last run, then k plain P blocks.  The return therefore
    prepends U k and e zeros to the underlying output. -/
theorem liftScan (u s t : List Bool) (c e k : Nat)
    (hpref : ∀ R, run0 M c (A (J++u++s) (H++R)) =
      some (A (J++s) (H++O e++U k++R)))
    (hs : Scan s t) :
    Scan (u++s) (U k++Z e++t) := by
  rcases hs with ⟨a,b,l,w,hl,hr⟩
  refine ⟨c+a,b+e+13*k,l,w++O e++U k,?_,?_⟩
  · intro R
    have h := join0 (hpref R) (hl (O e++U k++R))
    simpa only [List.append_assoc] using h
  · intro n R
    cases k with
    | zero =>
      have h := hr (e+n) R
      rw [oAdd,zAdd,zerosComm e n] at h
      simpa only [rep,List.nil_append,List.append_nil,List.append_assoc,
        Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using h
    | succ k =>
      have h0 := hr e (rep (I++[false]) k++I++O n++false::R)
      have h1 := rightBlocks k n (Z e++t) R
      have h := join0 h0 h1
      rw [show b+e+13*(k+1)+n=b+e+(13*k+(n+13)) by omega]
      simpa only [U_succ_split k,List.append_assoc,List.singleton_append,
        List.cons_append,List.nil_append,List.append_nil] using h

theorem leftPs (k : Nat) (L R : List Bool) :
    run0 M (15*k) (A (J++U k++L) (H++R)) =
      some (A (J++L) (H++U k++R)) :=
  sweepL M 0 J H P P 15 leftP k L R

theorem scanU (k : Nat) {s t : List Bool} (h : Scan s t) :
    Scan (U k++s) (U k++t) := by
  have hh := liftScan (U k) s t (15*k) 0 k
    (by intro R; simpa only [rep,List.nil_append,List.append_assoc] using leftPs k s R) h
  simpa only [rep,List.append_nil,List.nil_append] using hh

theorem scanQ5 {s t : List Bool} (h : Scan s t) :
    Scan (Q++Z 5++s) (P++Z 6++t) := by
  have hh := liftScan (Q++Z 5) s t 49 6 1
    (by intro R; simpa only [rep,List.append_nil,List.append_assoc] using leftQ5 s R) h
  simpa only [rep,List.append_nil,List.append_assoc] using hh

theorem scanQ5I {s t : List Bool} (h : Scan s t) :
    Scan (Q++W 5++s) (P++Z 10++t) := by
  have hh := liftScan (Q++W 5) s t 69 10 1
    (by intro R; simpa only [rep,List.append_nil,List.append_assoc] using leftQ5I s R) h
  simpa only [rep,List.append_nil,List.append_assoc] using hh

theorem scanQ5II {s t : List Bool} (h : Scan s t) :
    Scan (Q++W 5++I++s) (P++Z 14++t) := by
  have hh := liftScan (Q++W 5++I) s t 89 14 1
    (by intro R; simpa only [rep,List.append_nil,List.append_assoc] using leftQ5II s R) h
  simpa only [rep,List.append_nil,List.append_assoc] using hh

/-- Two scans add a P to the outer counter; t is the remaining core. -/
def Advance (s t : List Bool) : Prop :=
  ∃ u, Scan s u ∧ Scan u (P++t)

theorem advanceSeed : Advance (W 8) (W 12) := by
  refine ⟨Q++W 5,scanLarge 5 I,?_⟩
  have h := scanQ5I scanNil
  simp only [List.append_nil,List.append_assoc] at h ⊢
  exact h

theorem advance12 (L : List Bool) :
    Advance (W 12++L) (W 8++P++L) := by
  refine ⟨Q++W 9++L,?_,?_⟩
  · simpa only [List.append_assoc] using scanLarge 9 (I++L)
  · have h := scanQ5 (scanLarge 1 (I++L))
    simp only [List.append_assoc] at h ⊢
    exact h

theorem advance11 (L : List Bool) :
    Advance (W 11++L) (W 8++I++L) := by
  refine ⟨Q++W 8++L,?_,?_⟩
  · simpa only [List.append_assoc] using scanLarge 8 (I++L)
  · have h := scanQ5 (scanLarge 0 (I++L))
    simp only [List.append_assoc,rep,List.nil_append,List.append_nil] at h ⊢
    exact h

theorem advance15 (L : List Bool) :
    Advance (W 15++L) (W 8++W 4++L) := by
  refine ⟨Q++W 12++L,?_,?_⟩
  · simpa only [List.append_assoc] using scanLarge 12 (I++L)
  · have h := scanQ5 (scanLarge 4 (I++L))
    simp only [List.append_assoc] at h ⊢
    exact h

theorem advance84 (L : List Bool) :
    Advance (W 8++W 4++L) (W 12++P++L) := by
  refine ⟨Q++W 5++W 4++L,?_,?_⟩
  · simpa only [List.append_assoc] using scanLarge 5 (I++W 4++L)
  · have h := scanQ5I (scanLarge 1 (I++L))
    simp only [List.append_assoc] at h ⊢
    exact h

theorem advance8P (k : Nat) {s t : List Bool} (h : Scan s t) :
    Advance (W 8++U (k+1)++s) (W 11++U k++t) := by
  refine ⟨Q++W 5++U (k+1)++s,?_,?_⟩
  · simpa only [List.append_assoc] using scanLarge 5 (I++U (k+1)++s)
  · have hh := scanQ5I (scanU (k+1) h)
    simp only [uSucc k,List.append_assoc] at hh ⊢
    exact hh

theorem advance8IP (k : Nat) {s t : List Bool} (h : Scan s (P++t)) :
    Advance (W 8++I++U k++s) (W 15++U k++t) := by
  refine ⟨Q++W 5++I++U k++s,?_,?_⟩
  · simpa only [List.append_assoc] using scanLarge 5 (I++I++U k++s)
  · have hh := scanQ5II (scanU k h)
    have he : U k++(P++t)=P++(U k++t) := by
      rw [← List.append_assoc,← uSnoc,uSucc,List.append_assoc]
    simp only [List.append_assoc,he] at hh ⊢
    exact hh

theorem leftQBlank (R : List Bool) :
    run0 M 49 (A (J++Q) (H++R)) =
      some (A J (H++O 6++P++R)) := rfl
theorem scanQBlank : Scan Q (P++W 8) := by
  have hh := liftScan Q [] Q 49 6 1
    (by intro R; simpa only [List.append_nil,rep,List.append_assoc] using leftQBlank R)
    scanNil
  simp only [rep,List.append_nil,List.append_assoc] at hh ⊢
  exact hh

def Layer (k : Nat) (s : List Bool) : List Bool :=
  W 8++W 4++U k++s

/-- A finite chain of exact two-scan advances.  We do not assume there is
    an infinite orbit in defining this relation. -/
inductive Trace : Nat → List Bool → List Bool → Prop
  | nil (s : List Bool) : Trace 0 s s
  | snoc {n : Nat} {s u t : List Bool} :
      Trace n s u → Advance u t → Trace (n+1) s t

theorem Trace.append {a b : Nat} {s u t : List Bool}
    (h : Trace a s u) (g : Trace b u t) : Trace (a+b) s t := by
  induction g with
  | nil => simpa only [Nat.add_zero] using h
  | @snoc n _ _ _ _ edge ih =>
    rw [Nat.add_succ]
    exact Trace.snoc (ih h) edge

/-- The initial six edges, including the authentic blank-left boundarx. -/
theorem firstSix : Trace 6 (W 8) (Layer 0 (W 8)) := by
  have h0 := advanceSeed
  have h1 := advance12 []
  have h2 := advance8P 0 scanNil
  have h3 := advance11 Q
  have h4 := advance8IP 0 scanQBlank
  have h5 := advance15 (W 8)
  simp only [rep,List.nil_append,List.append_nil] at h1 h2 h4
  have h6 : Advance (W 15++W 8) (Layer 0 (W 8)) := by
    simpa only [Layer,rep,List.append_nil,List.nil_append] using h5
  exact Trace.snoc (Trace.snoc (Trace.snoc (Trace.snoc
    (Trace.snoc (Trace.snoc (Trace.nil _) h0) h1) h2) h3) h4) h6

/-- The key self-similarity: one certified advance at the suffix lifts to
    six certified advances at the next layer.  No hypothesis on suffix
    syntax, numerical size, or future reachability is used. -/
theorem sixLift (k : Nat) {s t : List Bool} (h : Advance s t) :
    Trace 6 (Layer k s) (Layer (k+1) t) := by
  rcases h with ⟨u,hg0,hg1⟩
  have h0 : Advance (Layer k s) (W 12++U (k+1)++s) := by
    have hh := advance84 (U k++s)
    simpa only [Layer,uSucc k,List.append_assoc] using hh
  have h1 : Advance (W 12++U (k+1)++s) (W 8++U (k+2)++s) := by
    have hh := advance12 (U (k+1)++s)
    simpa only [uSucc (k+1),List.append_assoc] using hh
  have h2 := advance8P (k+1) hg0
  have h3 : Advance (W 11++U (k+1)++u) (W 8++I++U (k+1)++u) := by
    simpa only [List.append_assoc] using advance11 (U (k+1)++u)
  have h4 := advance8IP (k+1) hg1
  have h5 : Advance (W 15++U (k+1)++t) (Layer (k+1) t) := by
    simpa only [Layer,List.append_assoc] using advance15 (U (k+1)++t)
  exact Trace.snoc (Trace.snoc (Trace.snoc (Trace.snoc
    (Trace.snoc (Trace.snoc (Trace.nil _) h0) h1) h2) h3) h4) h5

theorem liftTrace {n : Nat} {s t : List Bool} (h : Trace n s t) (k : Nat) :
    Trace (6*n) (Layer k s) (Layer (k+n) t) := by
  induction h with
  | nil s => simpa only [Nat.mul_zero,Nat.add_zero] using Trace.nil (Layer k s)
  | @snoc n s u t h edge ih =>
    have hh := Trace.append ih (sixLift (k+n) edge)
    simpa only [Nat.mul_succ,Nat.add_assoc] using hh

/-- Arbitrarily long finite exact chains follow by amplification of an
    already constructed finite chain; no coinductive assumption. -/
theorem arbitraryTrace (n : Nat) :
    ∃ k t, n ≤ k ∧ Trace k (W 8) t := by
  induction n with
  | zero => exact ⟨0,W 8,by omega,Trace.nil _⟩
  | succ n ih =>
    obtain ⟨k,t,hk,ht⟩ := ih
    have hh := liftTrace ht 0
    rw [Nat.zero_add] at hh
    exact ⟨6+6*k,Layer k t,by omega,Trace.append firstSix hh⟩

def Conf (k : Nat) (s : List Bool) : Z0 := A (Q++U k++s) H

theorem scanRuns {s t : List Bool} (h : Scan s t) (k : Nat) :
    ∃ c, 0<c ∧ run0 M c (Conf k s) = some (Conf k t) := by
  rcases h with ⟨a,b,l,w,hl,hr⟩
  have h0 : run0 M 18 (Conf k s) =
      some (A (J++U (k+1)++s) H) := by
    have hh := startRight (P++U k++s)
    simp only [Conf,uSucc k,List.append_assoc] at hh ⊢
    exact hh
  have h1 : run0 M (15*(k+1)) (A (J++U (k+1)++s) H) =
      some (A (J++s) (H++U (k+1))) := by
    simpa only [List.append_nil] using leftPs (k+1) s []
  have h2 := hl (U (k+1))
  have h3 : run0 M b (A l (H++w++U (k+1))) =
      some (A (false::t) (H++I++U k)) := by
    have hh := hr 0 (I++U k)
    have hu : U (k+1) = false::(I++U k) := rfl
    simpa only [Nat.add_zero,rep,List.nil_append,List.append_nil,hu,List.append_assoc]
      using hh
  have h4 := finishBlocks k t
  exact ⟨18+15*(k+1)+a+b+13*(k+1),by omega,
    join0 (join0 (join0 (join0 h0 h1) h2) h3) h4⟩

theorem advanceRuns {s t : List Bool} (h : Advance s t) (k : Nat) :
    ∃ c, 0<c ∧ run0 M c (Conf k s) = some (Conf (k+1) t) := by
  obtain ⟨u,h0,h1⟩ := h
  obtain ⟨a,ha,hr0⟩ := scanRuns h0 k
  obtain ⟨b,hb,hr1⟩ := scanRuns h1 k
  have hh := join0 hr0 hr1
  exact ⟨a+b,by omega,by simpa only [Conf,uSnoc k,List.append_assoc] using hh⟩

theorem traceRuns {n : Nat} {s t : List Bool} (h : Trace n s t) (k : Nat) :
    ∃ c, n ≤ c ∧ run0 M c (Conf k s) = some (Conf (k+n) t) := by
  induction h with
  | nil => exact ⟨0,by omega,by simp [run0]⟩
  | @snoc n s u t h edge ih =>
    obtain ⟨a,ha,h0⟩ := ih
    obtain ⟨b,hb,h1⟩ := advanceRuns edge (k+n)
    exact ⟨a+b,by omega,by simpa only [Nat.add_assoc] using join0 h0 h1⟩

theorem blankEntry : run0 M 169 ⟨0,[],[]⟩ = some (Conf 0 (W 8)) := rfl

theorem allDefinedFalse (n : Nat) :
    (run0 M n ⟨0,[],[]⟩).isSome = true := by
  obtain ⟨k,t,hk,ht⟩ := arbitraryTrace n
  obtain ⟨c,hc,hr⟩ := traceRuns ht 0
  have h := join0 blankEntry hr
  rw [show 169+c=n+(169+c-n) by omega,run0_add] at h
  cases he : run0 M n ⟨0,[],[]⟩ with
  | none => simp [he] at h
  | some z => rfl

theorem allDefined (v : Bool) (n : Nat) :
    (run0 (table v) n ⟨0,[],[]⟩).isSome = true := by
  cases v
  · exact allDefinedFalse n
  · rw [← blankAgreement n]; exact allDefinedFalse n

open BB6Coverage.Agent50Zipper
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  have hd : ((zrun (table v) n BB6Coverage.Agent31Pump.start).map project).isSome = true := by
    rw [run_project]; exact allDefined v n
  cases h : zrun (table v) n BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hd
  | some z =>
    have hh := zrun_sound (table v) m hm n BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at hh
    simp [hh]

theorem cover (v : Bool) (B : Nat) : Cover (DecidedBelow B) (table v) :=
  Cover.leaf _ (fun m hm => Or.inl (never v m hm))

#print axioms sixLift
#print axioms arbitraryTrace
#print axioms allDefined
#print axioms never
#print axioms cover
end BB6.Agent50ZeroLFRecursion
