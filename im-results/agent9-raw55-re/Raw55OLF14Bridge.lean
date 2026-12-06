import Raw55OLF1LB14Return
import Raw55OLF14Language

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9OLF14Bridge
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6.Agent9OLF14Language
open BB6.Agent9OLF14Language.Pkt
open BB6.Agent9OLF14Language.Mode
open BB6.Agent9Raw55OLF1LB14 (table)

/-- B/0 with nearest-first left ray excluding the scanned zero. -/
def B (L R : List Bool) : Z0 := ⟨1,false::L,R⟩

/-- Left stack representation of emitted packet p_n: reverse of 01^(n+2). -/
def packetRun : Pkt → List Bool
  | p0 => [true,true,false]
  | p2 => [true,true,true,true,false]
  | p3 => [true,true,true,true,true,false]
  | p5 => [true,true,true,true,true,true,true,false]

def packetRuns : List Pkt → List Bool
  | [] => []
  | a::as => packetRuns as ++ packetRun a

/-- The scan modes, including the copy/return phase. -/
def phase : Mode → List Bool → List Bool → Z0
  | x,L,R => B ([true,false]++L) (true::R)
  | y,L,R => B ([true,true,true,false]++L) (false::true::R)
  | z,L,R => B ([true,true,true,false]++L) (false::R)
  | w,L,R => B (false::L) (false::true::R)
  | copy,L,R => B (true::L) (false::false::R)

def edgeTarget (r : Mode) (out : List Pkt) (L R : List Bool) : Z0 :=
  if r = copy then phase copy L (word out++R)
  else phase r (packetRuns out++L) R

def edgeCost : Mode → Pkt → Nat
  | x,p0 => 6
  | x,p2 => 11
  | x,p3 => 7
  | x,p5 => 41
  | y,p0 => 8
  | y,p2 => 23
  | y,p3 => 43
  | y,p5 => 43
  | z,p0 => 4
  | z,p3 => 15
  | w,p0 => 8
  | w,p2 => 23
  | w,p3 => 34
  | w,p5 => 34
  | _,_ => 0

/-- Every defined transducer edge is an exact primitive execution for
arbitrary untouched left and right contexts. No assumption on their bits. -/
theorem edge_sound (q : Mode) (a : Pkt) (r : Mode) (out : List Pkt)
    (L R : List Bool) (h : BB6.Agent9OLF14Language.trans q a = some (r,out)) :
    run0 table (edgeCost q a) (phase q L (packet a++R)) =
      some (edgeTarget r out L R) := by
  cases q <;> cases a <;> simp [BB6.Agent9OLF14Language.trans] at h <;> rcases h with ⟨rfl,rfl⟩ <;> rfl

def finishCost : Mode → Nat
  | x => 41
  | y => 43
  | z => 15
  | w => 34
  | copy => 0

/-- End-of-word caps use the actual implicit zero padding. -/
theorem finish_sound (q : Mode) (L : List Bool) :
    run0 table (finishCost q) (phase q L []) =
      some (phase copy L (word (finish q))) := by
  cases q <;> rfl

def popCost : Pkt → Nat
  | p0 => 15
  | p2 => 21
  | p3 => 24
  | p5 => 30

theorem pop_one (a : Pkt) (L R : List Bool) :
    run0 table (popCost a) (phase copy (packetRun a++L) R) =
      some (phase copy L (packet a++R)) := by
  cases a <;> rfl

/-- Drain an arbitrary sequence of emitted left runs; the order of the
emitted packets is restored by the reversed stack and prepend operations. -/
theorem pop_many (as : List Pkt) (L R : List Bool) :
    ∃ n, run0 table n (phase copy (packetRuns as++L) R) =
      some (phase copy L (word as++R)) := by
  induction as generalizing L R with
  | nil => exact ⟨0,rfl⟩
  | cons a as ih =>
    obtain ⟨n,hn⟩ := ih (packetRun a++L) R
    have h := join0 hn (pop_one a L (word as++R))
    refine ⟨n+popCost a,?_⟩
    simpa only [packetRuns,word,List.append_assoc] using h

/-- The abstract packet scan transports to the exact original table,
including every finite cap, unbounded number of scan edges, and drain. -/
theorem scan_sound (q : Mode) (as bs : List Pkt) (L : List Bool)
    (h : scan q as = some bs) :
    ∃ n, run0 table n (phase q L (word as)) =
      some (phase copy L (word bs)) := by
  induction as generalizing q bs L with
  | nil =>
    have hb : finish q = bs := by simpa [scan] using h
    subst bs
    exact ⟨finishCost q,finish_sound q L⟩
  | cons a as ih =>
    cases ht : BB6.Agent9OLF14Language.trans q a with
    | none => simp [scan,ht] at h
    | some t =>
      rcases t with ⟨r,out⟩
      cases hs : scan r as with
      | none => simp [scan,ht,hs] at h
      | some tail =>
        have hb : out++tail = bs := by simpa [scan,ht,hs] using h
        subst bs
        have he := edge_sound q a r out L (word as) ht
        by_cases hr : r = copy
        · subst r
          have htail : as = tail := by simpa [scan_copy] using hs
          subst tail
          refine ⟨edgeCost q a,?_⟩
          simpa [edgeTarget,word,word_append] using he
        · obtain ⟨n,hn⟩ := ih r tail (packetRuns out++L) hs
          obtain ⟨k,hk⟩ := pop_many out L (word tail)
          have he' : run0 table (edgeCost q a) (phase q L (word (a::as))) =
              some (phase r (packetRuns out++L) (word as)) := by
            simpa only [edgeTarget,ite_eq_right hr,word] using he
          refine ⟨edgeCost q a+n+k,?_⟩
          simpa only [word_append] using join0 (join0 he' hn) hk

/-- Least significant digit first; the far-to-near physical encoding is
0101 for zero and 0111 for one. The sentinel is four ones. -/
def digit (b : Bool) : List Bool := [true,b,true,false]
def digits : List Bool → List Bool
  | [] => []
  | b::bs => digit b ++ digits bs

def sentinel : List Bool := [true,true,true,true]

def rootR (ds : List Bool) (R : List Bool) : Z0 :=
  B ([true,false]++digits ds++sentinel) ([true,false,false,true]++R)

def root (ds : List Bool) (as : List Pkt) : Z0 := rootR ds (word as)

def inc : List Bool → List Bool
  | [] => [false]
  | false::ds => true::ds
  | true::ds => false::inc ds

def zeroBlock : List Bool := [false,true,false,true]

def carryCfg (ds : List Bool) (k : Nat) (R : List Bool) : Z0 :=
  B (true::(digits ds++sentinel))
    ([false,false]++rep zeroBlock k++packet p0++R)

/-- Clear a one digit; the carry is represented by one more right packet
of four alternating bits. -/
theorem carry_one (L R : List Bool) :
    run0 table 18 (B (true::(digit true++L)) ([false,false]++R)) =
      some (B (true::L) ([false,false]++zeroBlock++R)) := by rfl

/-- Set the first zero digit and turn the head around. -/
theorem carry_zero (L R : List Bool) :
    run0 table 16 (B (true::(digit false++L)) ([false,false]++R)) =
      some (B (false::(digit true++L)) ([false,true]++R)) := by rfl

/-- Overflow is an exact execution into the real blank left boundary. -/
theorem carry_overflow (R : List Bool) :
    run0 table 74 (B (true::sentinel) ([false,false]++R)) =
      some (B (false::sentinel) ([false,true]++zeroBlock++R)) := by rfl

theorem sweep_one (L R : List Bool) :
    run0 table 8 (B (false::L) ([false,true]++zeroBlock++R)) =
      some (B (false::(digit false++L)) ([false,true]++R)) := by rfl

theorem sweep_cap (L R : List Bool) :
    run0 table 5 (B (false::L) ([false,true]++packet p0++R)) =
      some (B ([true,false]++L) ([true,false,false,true]++R)) := by rfl

/-- Sweep over an arbitrary number of zero digits. -/
theorem sweep_finish (k : Nat) (L R : List Bool) :
    run0 table (8*k+5)
      (B (false::L) ([false,true]++rep zeroBlock k++packet p0++R)) =
      some (B ([true,false]++rep (digit false) k++L)
        ([true,false,false,true]++R)) := by
  induction k generalizing L with
  | zero => exact sweep_cap L R
  | succ k ih =>
    have h1 := sweep_one L (rep zeroBlock k++packet p0++R)
    have h2 := ih (digit false++L)
    have h := join0 h1 h2
    rw [show 8*(k+1)+5=8+(8*k+5) by omega]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep (digit false) k) (digit false) L,
      rep_snoc] using h

theorem digits_append (xs ys : List Bool) : digits (xs++ys) = digits xs++digits ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,digits,ih,List.append_assoc]

theorem digits_zeros (k : Nat) : digits (List.replicate k false) = rep (digit false) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,digits,rep,ih]

theorem replicate_snoc_false (k : Nat) (xs : List Bool) :
    List.replicate (k+1) false++xs = List.replicate k false++false::xs := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih

/-- Every finite digit list increments, with overflow extending it by
one zero digit. The packet suffix is unchanged. -/
theorem carry_sound (ds : List Bool) (k : Nat) (R : List Bool) :
    ∃ n, run0 table n (carryCfg ds k R) =
      some (rootR (List.replicate k false++inc ds) R) := by
  induction ds generalizing k with
  | nil =>
    have h1 := carry_overflow (rep zeroBlock k++packet p0++R)
    have h2 := sweep_finish (k+1) sentinel R
    have h := join0 h1 h2
    refine ⟨74+(8*(k+1)+5),?_⟩
    simp only [carryCfg,digits,List.nil_append,rootR,inc,digits_append,digits_zeros,
      List.append_assoc] at *
    simpa only [rep,List.append_assoc,← List.append_assoc (rep (digit false) k) (digit false) sentinel,
      rep_snoc] using h
  | cons b ds ih =>
    cases b with
    | false =>
      have h1 := carry_zero (digits ds++sentinel) (rep zeroBlock k++packet p0++R)
      have h2 := sweep_finish k (digit true++digits ds++sentinel) R
      have h := join0 h1 h2
      refine ⟨16+(8*k+5),?_⟩
      simpa only [carryCfg,digits,rootR,inc,digits_append,digits_zeros,List.append_assoc] using h
    | true =>
      have h1 := carry_one (digits ds++sentinel) (rep zeroBlock k++packet p0++R)
      obtain ⟨n,hn⟩ := ih (k+1)
      have h1' : run0 table 18 (carryCfg (true::ds) k R) =
          some (carryCfg ds (k+1) R) := by
        simpa only [carryCfg,digits,rep,List.append_assoc] using h1
      refine ⟨18+n,?_⟩
      have he : List.replicate (k+1) false++inc ds =
          List.replicate k false++inc (true::ds) := by
        exact replicate_snoc_false k (inc ds)
      simpa only [he] using join0 h1' hn

theorem root_begin (ds : List Bool) (as : List Pkt) :
    run0 table 3 (root ds as) =
      some (phase x (packetRun p0++digits ds++sentinel) (word as)) := by rfl

/-- One complete authentic epoch, keeping the packet scan and the binary
carry separate. The cost is positive because the first edge costs three. -/
theorem epoch (ds : List Bool) (as bs : List Pkt)
    (hs : scan x as = some bs) :
    ∃ n, 0 < n ∧ run0 table n (root ds as) = some (root (inc ds) bs) := by
  obtain ⟨j,hj⟩ := scan_sound x as bs (packetRun p0++digits ds++sentinel) hs
  have hp := pop_one p0 (digits ds++sentinel) (word bs)
  have hp' : run0 table (popCost p0)
      (phase copy (packetRun p0++digits ds++sentinel) (word bs)) =
      some (carryCfg ds 0 (word bs)) := by
    simpa [carryCfg,rep,List.append_assoc,phase] using hp
  obtain ⟨k,hk⟩ := carry_sound ds 0 (word bs)
  refine ⟨3+j+popCost p0+k,by omega,?_⟩
  have h := join0 (join0 (join0 (root_begin ds as) hj) hp') hk
  simpa only [List.replicate_zero,List.nil_append,root] using h

/-- The true blank run reaches the first root, with one zero digit and
the accepted empty packet word. -/
theorem entry : run0 table 175 ⟨0,[],[]⟩ = some (root [false] []) := by rfl

/-- At every root there is a later authentic root whose packet word
remains accepted by the previously checked 19-state DFA. -/
theorem epoch_closed (ds : List Bool) (as : List Pkt)
    (ha : accept as = true) :
    ∃ bs n, accept bs = true ∧ 0 < n ∧
      run0 table n (root ds as) = some (root (inc ds) bs) := by
  obtain ⟨bs,hs,hb⟩ := closed as ha
  obtain ⟨n,hn,he⟩ := epoch ds as bs hs
  exact ⟨bs,n,hb,hn,he⟩

/-- Total orbit of packet words. The default is unreachable from an accepted
word, as the closed language theorem proves. -/
def nextWord (as : List Pkt) : List Pkt := (scan x as).getD []

theorem nextWord_spec (as : List Pkt) (ha : accept as = true) :
    scan x as = some (nextWord as) ∧ accept (nextWord as) = true := by
  obtain ⟨bs,hs,hb⟩ := closed as ha
  have he : nextWord as = bs := by simp [nextWord,hs]
  rw [he]
  exact ⟨hs,hb⟩

def packetOrbit : Nat → List Pkt
  | 0 => []
  | n+1 => nextWord (packetOrbit n)

def digitOrbit : Nat → List Bool
  | 0 => [false]
  | n+1 => inc (digitOrbit n)

theorem packetOrbit_accept (n : Nat) : accept (packetOrbit n) = true := by
  induction n with
  | zero => exact seed
  | succ n ih => exact (nextWord_spec _ ih).2

def family (n : Nat) : Z0 := root (digitOrbit n) (packetOrbit n)

theorem family_step (n : Nat) :
    ∃ k, 0 < k ∧ run0 table k (family n) = some (family (n+1)) :=
  epoch (digitOrbit n) (packetOrbit n) (packetOrbit (n+1))
    (nextWord_spec _ (packetOrbit_accept n)).1

noncomputable def clock (n : Nat) : Nat := Classical.choose (family_step n)

theorem clock_spec (n : Nat) :
    0 < clock n ∧ run0 table (clock n) (family n) = some (family (n+1)) :=
  Classical.choose_spec (family_step n)

/-- All compatible full machines are nonhalting on the actual blank tape. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 175 clock entry
    (fun n => (clock_spec n).1) (fun n => (clock_spec n).2) m hm

theorem cover (Bnd : Nat) : Cover (WeightedBound Bnd) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never Bnd m (never m hm)

theorem weighted_codes : Cover (WeightedBound 0)
    (fromCodes [7,19,11,0,13,1,14,17,4,20,6,24]) := cover 0

#print axioms edge_sound
#print axioms scan_sound
#print axioms carry_sound
#print axioms epoch_closed
#print axioms entry
#print axioms clock_spec
#print axioms never
#print axioms weighted_codes
end BB6.Agent9OLF14Bridge
