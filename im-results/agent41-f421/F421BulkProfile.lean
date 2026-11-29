import F421PostSecondaryF

namespace F421BulkProfile
open F421PendingCore F421PendingReplay F421PendingData F421TertiaryGuard
open BB6Coverage.Agent41F421.EpochWords

/-- All but the two weak terminal rows have ample P/Q budgets. The final
    two rows are recorded exactly at their physical positional scales. -/
def profile (B rank : Nat) : List PC → Prop
  | [] => rank=8215
  | c::cs =>
    (if rank<8213 then 12*B≤c.p ∧ 24*B+2≤c.q
      else if rank=8213 then c.p=2*B ∧ c.q=3*B-1
      else rank=8214 ∧ c.p=4*B ∧ c.q=3*B-1) ∧ profile (2*B) (rank+1) cs

structure Scan where
  rank : Nat
  scale : Nat
  sum : Nat
  gap : Nat
  extra : Nat
  deriving DecidableEq, Repr

def accept (s : Scan) (e : Event) (S n : Nat) : Prop :=
  if s.rank<8213 then 6≤e.rem ∧ 25≤4*S ∧ n+2≤(4*S-25)*s.scale
  else if s.rank=8213 then e.rem=1 ∧ S=1 ∧ n=1 ∧ s.extra=0
  else s.rank=8214 ∧ e.rem=2 ∧ S=1 ∧ n=1 ∧ s.extra=0

instance (s : Scan) (e : Event) (S n : Nat) : Decidable (accept s e S n) := by unfold accept; infer_instance

/-- The count/base difference is small; scale is capped at 32751.
    No cumulative credit or physical run is evaluated by this checker. -/
def step (s : Scan) (e : Event) : Option Scan :=
  if e.base ≠ s.rank ∨ e.count < s.rank then none else
  let S := s.sum + 2^(e.count-s.rank)
  let n := s.gap + 1
  if e.rem=0 then some {s with sum:=S,gap:=n}
  else if accept s e S n then
    some ⟨s.rank+1,min (2*s.scale) 32751,0,0,0⟩
  else none

def scan (s : Scan) : List Event → Option Scan
  | [] => some s
  | e::es => (step s e).bind fun t => scan t es

theorem scanAppend (s t u : Scan) (es fs : List Event) (h : scan s es=some t) (h' : scan t fs=some u) :
    scan s (es++fs)=some u := by
  induction es generalizing s with
  | nil => simp only [scan,Option.some.injEq] at h; subst s; exact h'
  | cons e es ih =>
    cases he : step s e with
    | none => simp [scan,he] at h
    | some v => simpa only [List.cons_append,scan,he,Option.bind_some] using ih v (by simpa only [scan,he,Option.bind_some] using h)

theorem creditStep (B rank last : Nat) (e : Event) (hB : B=4*2^rank) (he : rank≤e.count) :
    eventCredit last e+1=last+4*B*2^(e.count-rank) := by
  have hp : 0<2^e.count := Nat.pow_pos (by decide)
  have hpow : 2^e.count=2^rank*2^(e.count-rank) := by
    rw [←Nat.pow_add,show rank+(e.count-rank)=e.count by omega]
  have hmul : 16*2^e.count=4*B*2^(e.count-rank) := by rw [hpow,hB]; simp only [←Nat.mul_assoc,show 4*4=16 by decide]
  unfold eventCredit
  omega

theorem scanSound (s t : Scan) (es : List Event) (B prev last : Nat)
    (hB : B=4*2^s.rank) (hsmall : s.scale≤B)
    (hgap : last+s.gap=prev+4*B*s.sum+s.extra)
    (he : scan s es=some t) (hend : t.rank=8215) :
    profile B s.rank (F421PhysicalSource.decode B prev (output 4 last es)) := by
  induction es generalizing s B prev last with
  | nil => simp only [scan,Option.some.injEq] at he; subst s; exact hend
  | cons e es ih =>
    simp only [scan] at he
    unfold step at he
    split at he
    · contradiction
    · rename_i hbase
      have hb : e.base=s.rank := by omega
      have hc : s.rank≤e.count := by omega
      let S := s.sum+2^(e.count-s.rank)
      let n := s.gap+1
      let q := eventCredit last e
      have hcredit := creditStep B s.rank last e hB hc
      have hg : q+n=prev+4*B*S+s.extra := by
        dsimp [q,n,S]
        rw [Nat.mul_add]
        omega
      by_cases hz : e.rem=0
      · simp only [hz,ite_true,Option.bind_some] at he
        have hrec := ih {s with sum:=S,gap:=n} B prev q hB hsmall hg he
        simpa only [output,hz,ite_true,q] using hrec
      · simp only [hz,ite_false] at he
        by_cases htest : accept s e S n
        · simp only [show accept s e (s.sum+2^(e.count-s.rank)) (s.gap+1) from htest,ite_true,Option.bind_some] at he
          unfold accept at htest
          let u : Scan := ⟨s.rank+1,min (2*s.scale) 32751,0,0,0⟩
          have hBu : 2*B=4*2^u.rank := by dsimp [u]; rw [Nat.pow_succ,hB]; ac_rfl
          have hsu : u.scale≤2*B := by dsimp [u]; have h := Nat.min_le_left (2*s.scale) 32751; omega
          have hrec := ih u (2*B) q q hBu hsu (by simp [u]) he
          have hp : eventP 4 e=2*B*e.rem := by unfold eventP; rw [hb,hB]; ac_rfl
          simp only [output,hz,ite_false,F421PhysicalSource.decode,profile]
          change (if s.rank<8213 then 12*B≤eventP 4 e ∧ 24*B+2≤q-prev-B
            else if s.rank=8213 then eventP 4 e=2*B ∧ q-prev-B=3*B-1
            else s.rank=8214 ∧ eventP 4 e=4*B ∧ q-prev-B=3*B-1) ∧ _
          refine ⟨?_,hrec⟩
          rw [hp]
          by_cases hr : s.rank<8213
          · simp only [hr,ite_true] at htest ⊢
            obtain ⟨hrem,hS,hn⟩ := htest
            have hmul := Nat.mul_le_mul_left (4*S-25) hsmall
            have hEq : 4*B*S=(4*S-25)*B+25*B := by
              rw [←Nat.add_mul,show 4*S-25+25=4*S by omega]; ac_rfl
            have hP := Nat.mul_le_mul_left (2*B) hrem
            rw [hEq] at hg
            exact ⟨by omega,by omega⟩
          · simp only [hr,ite_false] at htest ⊢
            by_cases hr' : s.rank=8213
            · simp only [hr',ite_true] at htest ⊢
              obtain ⟨hrem,hS,hn,hx⟩ := htest
              rw [hrem]
              change S=1 at hS
              change n=1 at hn
              rw [hS,hn,hx] at hg
              exact ⟨by omega,by omega⟩
            · simp only [hr',ite_false] at htest ⊢
              obtain ⟨hR,hrem,hS,hn,hx⟩ := htest
              rw [hrem]
              change S=1 at hS
              change n=1 at hn
              rw [hS,hn,hx] at hg
              exact ⟨hR,by omega,by omega⟩
        · simp only [show ¬accept s e (s.sum+2^(e.count-s.rank)) (s.gap+1) from htest,ite_false,Option.bind_none] at he
          contradiction

#print axioms scanSound
end F421BulkProfile
