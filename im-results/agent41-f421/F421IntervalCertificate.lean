import F421PhysicalLedger

set_option linter.unusedSimpArgs false

namespace F421IntervalCertificate
open F421PhysicalLedger

/-- Birth is the first pre-cycle time at which the row exists. Stop is
exclusive. Stop H+1 denotes a survivor at the final frontier H. -/
structure Row where
  birth : Nat
  stop : Nat
  initial : Nat
  credit : Nat
  deriving DecidableEq, Repr

def active (t : Nat) (r : Row) : Bool := decide (r.birth≤t ∧ t<r.stop)

theorem active_iff (t : Nat) (r : Row) : active t r=true ↔ r.birth≤t ∧ t<r.stop := by
  simp [active]

theorem inactive_iff (t : Nat) (r : Row) : active t r=false ↔ ¬(r.birth≤t ∧ t<r.stop) := by
  simp [active]

def activeCount (t : Nat) (rs : List Row) : Nat := (rs.filter (active t)).length

def rate (B t : Nat) (pre : List Row) : Nat := 2*(B*2^activeCount t pre)

theorem rate_pos (B t : Nat) (pre : List Row) (hB : 0<B) : 0<rate B t pre := by
  unfold rate
  exact Nat.mul_pos (by decide) (Nat.mul_pos hB (Nat.pow_pos (by decide)))

theorem activeCount_snoc (t : Nat) (pre : List Row) (r : Row) :
    activeCount t (pre++[r]) = activeCount t pre + if active t r then 1 else 0 := by
  simp [activeCount,List.filter_append]
  split <;> simp_all

/-- Cumulative expenditure before time t. The cost of a row uses only
    strictly older rows, including those deleted during the same cycle. -/
def spent (B : Nat) (pre : List Row) (r : Row) : Nat → Nat
  | 0 => 0
  | t+1 => spent B pre r t + if active t r then rate B t pre else 0

theorem spent_mono (B : Nat) (pre : List Row) (r : Row) {s t : Nat} (h : s≤t) :
    spent B pre r s≤spent B pre r t := by
  induction t with
  | zero =>
    have he : s=0 := by omega
    subst s
    exact Nat.le_refl _
  | succ t ih =>
    by_cases he : s=t+1
    · subst s; omega
    · have hh := ih (by omega)
      simp only [spent]
      omega

theorem spent_before (B : Nat) (pre : List Row) (r : Row) (t : Nat) (ht : t≤r.birth) :
    spent B pre r t=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ha : active t r=false := (inactive_iff t r).2 (by omega)
    simp [spent,ha,ih (by omega)]

/-- A certificate has one scalar check per row. Exact spend certifies a death;
    strict remaining mass certifies a survivor. No intermediate lifetimes are
    supplied to this predicate. -/
def Valid (B H : Nat) (pre : List Row) (r : Row) : Prop :=
  r.birth<r.stop ∧ r.stop≤H+1 ∧
    if r.stop≤H then spent B pre r r.stop=r.initial
    else spent B pre r H<r.initial

theorem remaining_terminal (B H t : Nat) (pre : List Row) (r : Row)
    (hB : 0<B) (ht : t<H) (hv : Valid B H pre r) (ha : active t r=true) :
    r.initial-spent B pre r t=rate B t pre ↔ r.stop=t+1 := by
  have hact := (active_iff t r).1 ha
  have hstep : spent B pre r (t+1)=spent B pre r t+rate B t pre := by simp [spent,ha]
  have hr := rate_pos B t pre hB
  constructor
  · intro he
    have hEq : spent B pre r (t+1)=r.initial := by omega
    by_cases hn : r.stop=t+1
    · exact hn
    · exfalso
      have hn' : t+1<r.stop := by omega
      have hb : active (t+1) r=true := (active_iff _ _).2 (by omega)
      have hnext : spent B pre r (t+2)=spent B pre r (t+1)+rate B (t+1) pre := by simp [spent,hb]
      have hp := rate_pos B (t+1) pre hB
      by_cases hs : r.stop≤H
      · have hfinish : spent B pre r r.stop=r.initial := by simpa [hs] using hv.2.2
        have hm := spent_mono B pre r (s:=t+2) (t:=r.stop) (by omega)
        omega
      · have hfinish : spent B pre r H<r.initial := by simpa [hs] using hv.2.2
        have hm := spent_mono B pre r (s:=t+1) (t:=H) (by omega)
        omega
  · intro he
    have hs : r.stop≤H := by omega
    have hfinish : spent B pre r r.stop=r.initial := by simpa [hs] using hv.2.2
    rw [he] at hfinish
    omega

theorem remaining_step (B t : Nat) (pre : List Row) (r : Row) (ha : active t r=true) :
    r.initial-spent B pre r (t+1) = (r.initial-spent B pre r t)-rate B t pre := by
  simp [spent,ha,Nat.sub_sub]

def rowsAt (B t : Nat) (pre : List Row) : List Row → List Tag
  | [] => []
  | r::rs =>
    if active t r then (r.initial-spent B pre r t,r.credit)::rowsAt B t (pre++[r]) rs
    else rowsAt B t (pre++[r]) rs

def validRows (B H : Nat) (pre : List Row) : List Row → Prop
  | [] => True
  | r::rs => Valid B H pre r ∧ validRows B H (pre++[r]) rs

def Born (t : Nat) (rs : List Row) : Prop := ∀ r ∈ rs, r.birth≤t

theorem rowsAt_length (B t : Nat) (pre rs : List Row) :
    (rowsAt B t pre rs).length=activeCount t rs := by
  induction rs generalizing pre with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : active t r=true
    · simp [rowsAt,activeCount,List.filter_cons,h,ih]
    · have hh : active t r=false := by cases h' : active t r <;> simp_all
      simp [rowsAt,activeCount,List.filter_cons,hh,ih]

theorem rowsAt_append (B t : Nat) (pre xs ys : List Row) :
    rowsAt B t pre (xs++ys) = rowsAt B t pre xs ++ rowsAt B t (pre++xs) ys := by
  induction xs generalizing pre with
  | nil => simp [rowsAt]
  | cons r rs ih =>
    by_cases h : active t r=true
    · simp [rowsAt,h,ih,List.append_assoc]
    · have hh : active t r=false := by cases h' : active t r <;> simp_all
      simp [rowsAt,hh,ih,List.append_assoc]

theorem validRows_prefix (B H : Nat) (pre xs ys : List Row)
    (h : validRows B H pre (xs++ys)) : validRows B H pre xs := by
  induction xs generalizing pre with
  | nil => trivial
  | cons r rs ih => exact ⟨h.1,ih (pre++[r]) h.2⟩

/-- All old rows are processed in one physical budget sweep. The interval
    checks guarantee precisely which old rows disappear, even if many die
    in one cycle. The proof never assumes a proposed schedule is correct. -/
theorem sweep_rowsAt (B H t : Nat) (pre rs : List Row)
    (hB : 0<B) (ht : t<H) (hv : validRows B H pre rs) (hb : Born t rs) :
    physicalSweep (B*2^activeCount t pre) (rowsAt B t pre rs)=rowsAt B (t+1) pre rs := by
  induction rs generalizing pre with
  | nil => rfl
  | cons r rs ih =>
    have hborn := hb r (by simp)
    have htail : Born t rs := fun r hr => hb r (by simp [hr])
    have hrec := ih (pre++[r]) hv.2 htail
    by_cases ha : active t r=true
    · have hac := (active_iff _ _).1 ha
      have hscale : B*2^activeCount t (pre++[r])=2*(B*2^activeCount t pre) := by
        rw [activeCount_snoc,ha]
        simp only [ite_true,Nat.pow_succ]
        ac_rfl
      rw [hscale] at hrec
      have hterm := remaining_terminal B H t pre r hB ht hv.1 ha
      by_cases hn : active (t+1) r=true
      · have hn' := (active_iff _ _).1 hn
        have hne : r.initial-spent B pre r t≠2*(B*2^activeCount t pre) := by
          intro he
          have he' := hterm.1 he
          omega
        simp only [rowsAt,ha,hn,ite_true,physicalSweep,ite_eq_right hne,hrec]
        rw [remaining_step B t pre r ha]
        rfl
      · have hnfalse : active (t+1) r=false := by cases h' : active (t+1) r <;> simp_all
        have hn' := (inactive_iff _ _).1 hnfalse
        have hstop : r.stop=t+1 := by omega
        have he : r.initial-spent B pre r t=2*(B*2^activeCount t pre) := hterm.2 hstop
        simp only [rowsAt,ha,hnfalse,ite_true,ite_false,physicalSweep,ite_eq_left he,hrec,Bool.false_eq_true]
    · have haf : active t r=false := by cases h' : active t r <;> simp_all
      have hh := (inactive_iff _ _).1 haf
      have hnf : active (t+1) r=false := (inactive_iff _ _).2 (by omega)
      have he : activeCount t (pre++[r])=activeCount t pre := by simp [activeCount_snoc,haf]
      rw [he] at hrec
      simp only [rowsAt,haf,hnf,Bool.false_eq_true,ite_false,hrec]

def snapshot (B t : Nat) (rs : List Row) := rowsAt B t [] rs

/-- The birth's mass and credit depend only on the old population count and
    latest cumulative credit. The interval calculation verifies old rows. -/
def BirthStep (B t : Nat) (old : List Row) (r : Row) : Prop :=
  r.birth=t+1 ∧ r.birth<r.stop ∧
    r.initial=4*B*2^activeCount t old ∧
    r.credit=lastCredit 0 (snapshot B t old)+(16*2^activeCount t old-1)

theorem snapshot_step (B H t : Nat) (old : List Row) (r : Row)
    (hB : 0<B) (ht : t<H) (hv : validRows B H [] old)
    (hb : Born t old) (hs : BirthStep B t old r) :
    physicalNext B (snapshot B t old)=snapshot B (t+1) (old++[r]) := by
  have hsw := sweep_rowsAt B H t [] old hB ht hv hb
  have hsw' : physicalSweep B (snapshot B t old)=snapshot B (t+1) old := by
    simpa [snapshot,activeCount] using hsw
  have ha : active (t+1) r=true := (active_iff _ _).2 (by have := hs.1; have := hs.2.1; omega)
  have hz : spent B old r (t+1)=0 := spent_before B old r _ (by have := hs.1; omega)
  have hl : (snapshot B t old).length=activeCount t old := rowsAt_length B t [] old
  unfold physicalNext
  rw [hsw',hl]
  have hsnap : snapshot B (t+1) (old++[r]) = snapshot B (t+1) old ++ [(r.initial,r.credit)] := by
    simp only [snapshot,rowsAt_append,List.nil_append,rowsAt,ha,ite_true,hz,Nat.sub_zero]
  rw [hsnap,hs.2.2.1,hs.2.2.2]

/-- One birth per cycle, in chronological order. The old-list validity
    conditions are checked separately, once per row for the entire horizon. -/
def BirthPlan (B H t : Nat) (old : List Row) : List Row → Prop
  | [] => True
  | r::rs => t<H ∧ BirthStep B t old r ∧ BirthPlan B H (t+1) (old++[r]) rs

/-- A complete interval ledger certifies the exact physical endpoint by
    induction on cycles; every death and surviving run is covered. -/
theorem interval_replay (B H t : Nat) (old future : List Row)
    (hB : 0<B) (hv : validRows B H [] (old++future))
    (hb : Born t old) (hp : BirthPlan B H t old future) :
    physicalIterate B future.length (snapshot B t old)=
      snapshot B (t+future.length) (old++future) := by
  induction future generalizing old t with
  | nil => simp [physicalIterate]
  | cons r rs ih =>
    have hvo := validRows_prefix B H [] old (r::rs) hv
    have hs := snapshot_step B H t old r hB hp.1 hvo hb hp.2.1
    have hv' : validRows B H [] ((old++[r])++rs) := by simpa [List.append_assoc] using hv
    have hb' : Born (t+1) (old++[r]) := by
      intro x hx
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with h|h
      · have := hb x h; omega
      · subst x; have := hp.2.1.1; omega
    have hi := ih (t+1) (old++[r]) hv' hb' hp.2.2
    simp only [List.length_cons,physicalIterate,hs,hi,List.append_assoc,List.singleton_append]
    congr 1
    omega

#print axioms remaining_terminal
#print axioms sweep_rowsAt
#print axioms snapshot_step
#print axioms interval_replay
end F421IntervalCertificate
