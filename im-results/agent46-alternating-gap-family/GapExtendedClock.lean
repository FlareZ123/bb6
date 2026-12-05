import GapExtendedSpan
set_option linter.unusedSimpArgs false
namespace BB6Coverage.Agent46GapExt

def tokenClock (d : Sep) (r : Run) : Nat :=
  match d with
  | .one => 9*r.val-6
  | .two => 9*r.val+9

def tailClock : Tail → Nat
  | [] => 0
  | (d,r)::T => tokenClock d r + tailClock T

/-- A direct source-level clock bound, amortizing run length and the
    additional zero separator independently. -/
theorem decode_clock (a : First) (G : List Nat) (T : Tail) :
    (decode a G T).1 ≤ a.val + tailClock T + 16 := by
  fun_induction decode a G T
  case case1 => rename_i a G; cases a <;> simp [endCost,First.val,tailClock]
  case case2 => rename_i a G d b; cases a <;> cases d <;> cases b <;> simp [pairCost,First.val,tailClock,tokenClock,Run.val] <;> omega
  case case3 =>
    rename_i a G d b c T z ih
    dsimp [z]
    cases d <;> cases b <;> cases c <;> simp [pairCost,First.val,tailClock,tokenClock,Run.val,First.after] at * <;> omega
  case case4 =>
    rename_i a G d b c T z ih
    dsimp [z]
    cases d <;> cases b <;> cases c <;> simp [pairCost,First.val,tailClock,tokenClock,Run.val,t1] at * <;> omega

def alpha : Variant → Nat
  | .lc1 => 5
  | .lc0 => 7
  | .le0 => 6

def phaseClock (v : Variant) : Phase → Nat :=
  match v with
  | .lc1 => fun p => match p with
    | .a => 16
    | .b h e => (if e then 35 else 23) + 9*(h.val-1)
    | .f h => 20 + 9*(h.val-1)
  | .lc0 => fun p => match p with
    | .a => 18
    | .b h e => (if e then 29 else 21) + 9*(h.val-1)
    | .f h => 26 + 9*(h.val-1)
  | .le0 => fun p => match p with
    | .a => 25
    | .b h e => (if e then 40 else 30) + 9*(h.val-1)
    | .f h => 31 + 9*(h.val-1)

def scanCharge (s : ScanResult) : Nat :=
  s.cost + match s.stop with
  | .exit _ a T => a.val + tailClock T
  | .halt .. => 0

theorem scanCharge_bump (n : Nat) (s : ScanResult) :
    scanCharge (bump n s) = n + scanCharge s := by
  cases s
  simp [scanCharge,bump,Nat.add_assoc]

macro "clock_simp" : tactic => `(tactic| simp [scanCharge,alpha,phaseClock,span,tailClock,tokenClock,u,t1,t2,bt,bh,bm,First.val,Small.val,Small.run,Small.inc,Run.val] at * <;> omega)

set_option maxHeartbeats 2000000 in
theorem scan_clock (v : Variant) (p : Phase) (G : List Nat) (T : Tail) :
    scanCharge (scan v p G T) ≤ alpha v*span G + phaseClock v p + tailClock T := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals try simp only [scanCharge_bump]
  case case7 => rename_i h e T; cases h <;> cases e <;> cases v <;> clock_simp
  case case8 => rename_i h e T; cases h <;> cases e <;> cases v <;> clock_simp
  case case9 => rename_i h e G T ih; cases h <;> cases e <;> cases v <;> clock_simp
  case case10 => rename_i h e n G T; cases h <;> cases e <;> cases v <;> clock_simp
  case case11 => rename_i h e G T ih; cases h <;> cases e <;> cases v <;> clock_simp
  case case12 => rename_i h e G T ih; cases h <;> cases e <;> cases v <;> clock_simp
  case case13 => rename_i h e n G T; cases h <;> cases e <;> cases v <;> clock_simp
  case case14 => rename_i h G T; cases h <;> cases v <;> clock_simp
  case case15 => rename_i h T; cases h <;> clock_simp
  case case16 => rename_i h T; cases h <;> clock_simp
  case case17 => rename_i h T ih; rw [scan.eq_1]; cases h <;> clock_simp
  case case18 => rename_i h T; cases h <;> clock_simp
  case case19 => rename_i h G T ih; cases h <;> clock_simp
  case case20 => rename_i h G T ih; cases h <;> clock_simp
  case case21 => rename_i h n G T; cases h <;> clock_simp
  case case22 => rename_i h G T; cases h <;> clock_simp
  case case23 => rename_i h G T ih; cases h <;> clock_simp
  case case24 => rename_i h G T ih; cases h <;> clock_simp
  case case25 => rename_i h G T ih; cases h <;> clock_simp
  case case26 => rename_i h G T ih; cases h <;> clock_simp
  case case27 => rename_i h G T ih; cases h <;> clock_simp
  case case28 => rename_i h G T ih; cases h <;> clock_simp
  case case29 => rename_i h G T ih; cases h <;> clock_simp
  case case30 => rename_i h G T ih; cases h <;> clock_simp
  case case31 => rename_i h G T ih; cases h <;> clock_simp
  case case32 => rename_i h G T ih; cases h <;> clock_simp
  case case33 => rename_i h n G T; cases h <;> clock_simp
  case case34 => rename_i h n G T; cases h <;> clock_simp
  case case35 => rename_i h n G T ih; cases h <;> clock_simp
  all_goals cases v <;> clock_simp

def returnTime : ReturnResult → Nat
  | .live c _ => c
  | .halted c => c

theorem canonical_clock (v : Variant) (G : List Nat) :
    returnTime (canonical v G) ≤ 7*span G+44 := by
  unfold canonical
  have hc := scan_clock v .a G [u]
  generalize hs : scan v .a G [u] = s at hc ⊢
  cases s with
  | mk k stop =>
    cases stop with
    | halt J b T => cases v <;> simp [returnTime,scanCharge,alpha,phaseClock,tailClock,tokenClock,u,t1,Run.val] at * <;> omega
    | exit J a T =>
      have hd := decode_clock a J T
      cases v <;> simp [returnTime,scanCharge,alpha,phaseClock,tailClock,tokenClock,u,t1,Run.val] at * <;> omega

#print axioms decode_clock
#print axioms scan_clock
#print axioms canonical_clock
end BB6Coverage.Agent46GapExt
