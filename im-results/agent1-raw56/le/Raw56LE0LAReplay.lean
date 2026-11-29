import Raw56LE0LAMacro

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE0LAReplay
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent4Raw56.LE0LAMacro
open BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent47CanonicalFrontier

/-- Each block represents a positive number of copies of a nonempty word. -/
structure Block where
  bit : Bool
  tail : List Bool
  extra : Nat
  deriving DecidableEq, Repr

def Block.word (b : Block) := b.bit :: b.tail
abbrev Tape := List Block

def decode : Tape → List Bool
  | [] => []
  | b::bs => rep b.word (b.extra+1) ++ decode bs

/-- Prepend repeated words; merge only identical adjacent atoms. -/
def put (w : List Bool) (n : Nat) (xs : Tape) : Tape :=
  match w,n with
  | [],_ => xs
  | _,0 => xs
  | b::bs,k+1 => match xs with
    | [] => [⟨b,bs,k⟩]
    | a::as => if a.word = b::bs then ⟨b,bs,k+1+a.extra⟩::as else ⟨b,bs,k⟩::a::as

theorem rep_nil (n : Nat) : rep [] n = [] := by induction n <;> simp_all [rep]

theorem decode_put (w : List Bool) (n : Nat) (xs : Tape) :
    decode (put w n xs) = rep w n ++ decode xs := by
  cases w with
  | nil => simp [put,rep_nil]
  | cons b bs =>
    cases n with
    | zero => rfl
    | succ k =>
      cases xs with
      | nil => rfl
      | cons a as =>
        by_cases h : a.word = b::bs
        · simp only [put,h,if_pos]
          change rep (b::bs) (k+1+a.extra+1) ++ decode as =
            rep (b::bs) (k+1) ++ (rep (a.bit::a.tail) (a.extra+1) ++ decode as)
          have he : a.bit::a.tail=b::bs := h
          rw [he,show k+1+a.extra+1=(k+1)+(a.extra+1) by omega,rep_add]
          simp only [List.append_assoc]
        · simp only [put,h,if_neg]; rfl

def pushBits : List Bool → Tape → Tape
  | [],xs => xs
  | b::bs,xs => put [b] 1 (pushBits bs xs)

theorem decode_pushBits (w : List Bool) (xs : Tape) :
    decode (pushBits w xs) = w ++ decode xs := by
  induction w with
  | nil => rfl
  | cons b bs ih => rw [pushBits,decode_put,ih]; rfl

def pop : Tape → Bool × Tape
  | [] => (false,[])
  | b::bs => (b.bit,pushBits b.tail (put b.word b.extra bs))

theorem decode_pop (xs : Tape) :
    (pop xs).1 = (decode xs).headD false ∧ decode (pop xs).2 = (decode xs).tail := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as =>
    constructor
    · rfl
    · simp only [pop,decode_pushBits,decode_put,decode,rep,Block.word,List.cons_append,List.tail_cons,List.append_assoc]

/-- Strip a prefix only when one compressed atom can supply it. A failed
    match provides no certificate. -/
def strip (w : List Bool) (n : Nat) (xs : Tape) : Option Tape :=
  if n=0 then some xs else match xs with
    | [] => none
    | b::bs => if b.word=w ∧ n≤b.extra+1 then some (put w (b.extra+1-n) bs) else none

theorem strip_sound {w : List Bool} {n : Nat} {xs ys : Tape}
    (h : strip w n xs = some ys) : decode xs = rep w n ++ decode ys := by
  by_cases hn : n=0
  · subst n; simp [strip] at h; subst ys; rfl
  · cases xs with
    | nil => simp [strip,hn] at h
    | cons b bs =>
      by_cases hb : b.word=w ∧ n≤b.extra+1
      · simp [strip,hn,hb] at h
        subst ys
        rw [decode,decode_put,hb.1,← List.append_assoc,← rep_add,
          show n+(b.extra+1-n)=b.extra+1 by omega]
      · simp [strip,hn,hb] at h

structure Conf where
  q : Fin 6
  l : Tape
  r : Tape
  deriving DecidableEq, Repr

def Conf.expand (c : Conf) : Z0 := ⟨c.q,decode c.l,decode c.r⟩

def rawStep (v : Variant) (c : Conf) : Option Conf :=
  match (table v (c.q,(pop c.l).1)).bind id with
  | none => none
  | some mv => if mv.right then
      some ⟨mv.next,put [(pop c.r).1] 1 (put [mv.write] 1 (pop c.l).2),(pop c.r).2⟩
    else some ⟨mv.next,(pop c.l).2,put [mv.write] 1 c.r⟩

theorem rawStep_sound (v : Variant) (c : Conf) :
    (rawStep v c).map Conf.expand = step0 (table v) c.expand := by
  obtain ⟨hlb,hlt⟩ := decode_pop c.l
  obtain ⟨hrb,hrt⟩ := decode_pop c.r
  unfold rawStep step0 Conf.expand
  rw [← hlb]
  cases h : (table v (c.q,(pop c.l).1)).bind id with
  | none => simp only [h,Option.map_none]
  | some mv =>
    cases hm : mv.right <;> simp only [h,hm,Bool.false_eq_true,if_false,if_true,Option.map_some,Conf.expand,move0,decode_put,rep,List.nil_append,List.cons_append,List.append_nil,hlt,hrb,hrt]

def rawRun (v : Variant) : Nat → Conf → Option Conf
  | 0,c => some c
  | n+1,c => (rawStep v c).bind (rawRun v n)

theorem rawRun_sound (v : Variant) (n : Nat) (c : Conf) :
    (rawRun v n c).map Conf.expand = run0 (table v) n c.expand := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [rawRun,run0,← rawStep_sound]
    cases h : rawStep v c with
    | none => rfl
    | some d => exact ih d

inductive Cmd where
  | raw (n : Nat)
  | popP (n : Nat)
  | scanBlank (n : Nat) -- n+1 scans
  | scanQ (n : Nat)
  | transfer (n : Nat)
  | transferEnd (n : Nat) -- n+1 transfers
  deriving DecidableEq, Repr

def exec (v : Variant) (c : Conf) : Cmd → Option (Nat × Conf)
  | .raw n => (rawRun v n c).map fun d => (n,d)
  | .popP n => if c.q = 4 then
      match strip P n c.l with
      | some l => some (5*n,⟨4,l,put [true] (3*n) c.r⟩)
      | none => none
    else none
  | .scanBlank n => if c.q = 4 ∧ c.l = [] then
      match strip [true] (3*(n+1)+1) c.r with
      | some r => some (7*(n+1),⟨4,put Q 1 (put P n []),put [true] 1 r⟩)
      | none => none
    else none
  | .scanQ n => if c.q = 4 then
      match strip Q 1 c.l, strip [true] (3*n+1) c.r with
      | some l,some r => some (7*n,⟨4,put Q 1 (put P n l),put [true] 1 r⟩)
      | _,_ => none
    else none
  | .transfer n => if c.q = 4 ∧ c.l = [] then
      match strip [true] (3*n) c.r with
      | none => none
      | some r => match strip [false] 1 r with
        | none => none
        | some r' => some (transferCost n,⟨4,[],put [false] 1 (put [true] (5*n) r')⟩)
    else none
  | .transferEnd n => if c.q = 4 ∧ c.l = [] then
      match strip [true] (3*(n+1)) c.r with
      | none => none
      | some r => if r = [] then some (transferCost (n+1),⟨4,[],put [false] 1 (put [true] (5*(n+1)) [])⟩) else none
    else none

/-- Each successful compressed instruction is an exact raw transition count. -/
theorem exec_sound (v : Variant) (c d : Conf) (a : Cmd) (n : Nat)
    (h : exec v c a = some (n,d)) : run0 (table v) n c.expand = some d.expand := by
  cases a with
  | raw k =>
    simp only [exec] at h
    cases hr : rawRun v k c with
    | none => simp [hr] at h
    | some d' =>
      simp only [hr,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [← rawRun_sound,hr]; rfl
  | popP k =>
    simp only [exec] at h
    split at h
    · rename_i hq
      cases hl : strip P k c.l with
      | none => simp [hl] at h
      | some l =>
        simp only [hl,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [Conf.expand,hq,decode_put]
        rw [strip_sound hl]
        exact popMany v k (decode l) (decode c.r)
    · contradiction
  | scanBlank k =>
    simp only [exec] at h
    split at h
    · rename_i hc
      cases hr : strip [true] (3*(k+1)+1) c.r with
      | none => simp [hr] at h
      | some r =>
        simp only [hr,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [Conf.expand,hc.1,hc.2,decode,decode_put,rep,List.append_nil,List.cons_append]
        rw [strip_sound hr]
        simpa only [E,T,Q,rep,List.cons_append,List.append_nil,List.nil_append,List.append_assoc] using scanFromBlank v k (decode r)
    · contradiction
  | scanQ k =>
    simp only [exec] at h
    split at h
    · rename_i hq
      cases hl : strip Q 1 c.l with
      | none => simp [hl] at h
      | some l =>
        cases hr : strip [true] (3*k+1) c.r with
        | none => simp [hl,hr] at h
        | some r =>
          simp only [hl,hr,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [Conf.expand,hq,decode_put]
          rw [strip_sound hl,strip_sound hr]
          simpa only [E,T,Q,rep,List.append_nil,List.nil_append,List.cons_append,List.append_assoc] using scanMany v k (decode l) (decode r)
    · contradiction
  | transfer k =>
    simp only [exec] at h
    split at h
    · rename_i hc
      cases hr : strip [true] (3*k) c.r with
      | none => simp [hr] at h
      | some r =>
        cases hr' : strip [false] 1 r with
        | none => simp [hr,hr'] at h
        | some r' =>
          simp only [hr,hr',Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [Conf.expand,hc.1,hc.2,decode,decode_put]
          rw [strip_sound hr,strip_sound hr']
          exact transfer v k (decode r')
    · contradiction
  | transferEnd k =>
    simp only [exec] at h
    split at h
    · rename_i hc
      cases hr : strip [true] (3*(k+1)) c.r with
      | none => simp [hr] at h
      | some r =>
        simp only [hr] at h
        split at h
        · rename_i he
          simp only [Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [Conf.expand,hc.1,hc.2,decode,decode_put,List.append_nil]
          rw [strip_sound hr,he,decode,List.append_nil]
          exact transferEnd v k
        · contradiction
    · contradiction

def replay (v : Variant) : List Cmd → Conf → Option (Nat × Conf)
  | [],c => some (0,c)
  | a::as,c => match exec v c a with
    | none => none
    | some (n,d) => match replay v as d with
      | none => none
      | some (k,e) => some (n+k,e)

theorem replay_sound (v : Variant) (as : List Cmd) (c d : Conf) (n : Nat)
    (h : replay v as c = some (n,d)) : run0 (table v) n c.expand = some d.expand := by
  induction as generalizing c d n with
  | nil => simp only [replay,Option.some.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  | cons a as ih =>
    simp only [replay] at h
    cases he : exec v c a with
    | none => simp [he] at h
    | some x =>
      rcases x with ⟨k,e⟩
      cases hr : replay v as e with
      | none => simp [he,hr] at h
      | some y =>
        rcases y with ⟨j,f⟩
        simp only [he,hr,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact join0 (exec_sound v c e a k he) (ih e f j hr)

def startC : Conf := ⟨0,[],[]⟩
def read (c : Conf) : Slot := (c.q,(pop c.l).1)

def check (v : Variant) (as : List Cmd) (n : Nat) (s : Slot) : Bool :=
  match replay v as startC with
  | none => false
  | some (k,c) => decide (k=n ∧ read c=s)

theorem check_sound {v : Variant} {as : List Cmd} {n : Nat} {s : Slot}
    (h : check v as n s = true) : (knownRun (table v) n).map readSlot = some s := by
  unfold check at h
  cases hr : replay v as startC with
  | none => simp [hr] at h
  | some x =>
    rcases x with ⟨k,c⟩
    simp only [hr,decide_eq_true_eq] at h
    obtain ⟨rfl,hs⟩ := h
    have hrun := replay_sound v as startC c k hr
    have hz : (zrun (table v) k start).map project = some c.expand :=
      (run_project (table v) k start).trans hrun
    rw [knownRun_zip]
    cases he : zrun (table v) k start with
    | none => simp [he] at hz
    | some z =>
      simp only [he,Option.map_some,Option.some.injEq] at hz
      have hh := decode_pop c.l
      have hq : z.q=c.q := congrArg Z0.q hz
      have hl : z.l=decode c.l := congrArg Z0.l hz
      simp only [he,Option.map_some,read_embed,hq,hl,← hh.1,read] at ⊢
      exact congrArg some hs

/-- A one-hole table is closed at a weighted bound by an exact compressed
    trace to its last hole, using the original certificate constructor. -/
theorem lastBound (v : Variant) (as : List Cmd) (n B : Nat)
    (h : check v as n (1,true) = true)
    (hw : weightOK (table v) (1,true) n B = true) :
    ∀ m, compatible (table v) m → WeightedBound B m := by
  have hr := check_sound h
  cases hrun : knownRun (table v) n with
  | none => simp [hrun] at hr
  | some c =>
    have hs : readSlot c = (1,true) := by simpa [hrun] using hr
    have root : table v initialSlot = some (some ⟨true,true,1⟩) := by cases v <;> rfl
    have hh : table v (1,true) = none := by cases v <;> rfl
    have hrest : restOK (table v) (1,true) = true := by cases v <;> decide
    have cert : WeightedTNFCertificate B (table v) 6 :=
      .lastHole root (support6 _) (by decide) hrun (by simpa [hs] using hh)
        (by simpa [hs] using restOK_sound (table v) (1,true) hrest)
        (by simpa [hs] using weightOK_sound (table v) (1,true) n B hw)
    exact cert.sound

#print axioms exec_sound
#print axioms replay_sound
#print axioms check_sound
#print axioms lastBound
end BB6.Agent4Raw56.LE0LAReplay
