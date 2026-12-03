import E2B20LateF1

namespace BB6.Agent48LateF1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Nonempty word repeated extra+1 times. -/
structure Chunk where
  b : Bool
  bs : List Bool
  extra : Nat
  deriving DecidableEq, Repr
abbrev Word := List Chunk
abbrev Stack := List (Nat × Nat)
def decode : Word → List Bool
  | [] => []
  | c::cs => rep (c.b::c.bs) (c.extra+1) ++ decode cs

theorem decode_append (a b : Word) : decode (a++b) = decode a ++ decode b := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append,decode,ih,List.append_assoc]

def restChunk (c : Chunk) (cs : Word) : Word :=
  match c.extra with
  | 0 => cs
  | k+1 => { c with extra := k } :: cs

def pop (s : Word) : Bool × Word :=
  match s with
  | [] => (false,[])
  | c::cs =>
    let r := restChunk c cs
    match c.bs with
    | [] => (c.b,r)
    | b::bs => (c.b,⟨b,bs,0⟩::r)

theorem pop_sound (s : Word) :
    (decode s).headD false = (pop s).1 ∧ (decode s).tail = decode (pop s).2 := by
  cases s with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs =>
    rcases c with ⟨b,bs,k⟩
    cases bs <;> cases k <;> exact ⟨rfl,rfl⟩

def repN (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => a::repN a n

theorem repN_add (a n k : Nat) : repN a (n+k) = repN a n ++ repN a k := by
  induction n with
  | zero => simp [repN]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [repN,List.cons_append,ih]

def expand : Stack → List Nat
  | [] => []
  | (a,k)::s => repN a (k+1) ++ expand s

def push (a k : Nat) (s : Stack) : Stack :=
  match s with
  | [] => [(a,k)]
  | (b,j)::ss => if a=b then (a,k+j+1)::ss else (a,k)::(b,j)::ss

theorem push_sound (a k : Nat) (s : Stack) :
    expand (push a k s) = repN a (k+1) ++ expand s := by
  cases s with
  | nil => rfl
  | cons p ss =>
    rcases p with ⟨b,j⟩
    by_cases h : a=b
    · subst b
      simp only [push,ite_true,expand]
      rw [show k+j+1+1=(k+1)+(j+1) by omega,repN_add,List.append_assoc]
    · simp [push,h,expand]

def top (s : Stack) : Option (Nat × Stack) :=
  match s with
  | [] => none
  | (a,0)::ss => some (a,ss)
  | (a,k+1)::ss => some (a,(a,k)::ss)

theorem top_sound (s : Stack) (a : Nat) (ss : Stack) (h : top s = some (a,ss)) :
    expand s = a::expand ss := by
  cases s with
  | nil => simp [top] at h
  | cons p r =>
    rcases p with ⟨b,j⟩
    cases j <;> simp only [top,Option.some.injEq,Prod.mk.injEq] at h
    · obtain ⟨rfl,rfl⟩ := h; rfl
    · obtain ⟨rfl,rfl⟩ := h; rfl

def cWeight : Stack → Nat
  | [] => 0
  | (a,k)::s => (a+2)*(k+1) + cWeight s

theorem weight_repN (a n : Nat) (s : List Nat) :
    weight (repN a n ++ s) = (a+2)*n + weight s := by
  induction n with
  | zero => simp [repN]
  | succ n ih => simp only [repN,List.cons_append,weight,ih,Nat.mul_succ]; omega

theorem weight_sound (s : Stack) : cWeight s = weight (expand s) := by
  induction s with
  | nil => rfl
  | cons p ss ih =>
    rcases p with ⟨a,k⟩
    simp only [cWeight,expand,weight_repN,ih]

def emit : Stack → Word
  | [] => []
  | (a,k)::s => emit s ++ [⟨true,false::rep [false] a,k⟩]

theorem out_repN (a n : Nat) (s : List Nat) :
    out (repN a n ++ s) = out s ++ rep (true::false::rep [false] a) n := by
  induction n with
  | zero => simp [repN,rep]
  | succ n ih =>
    simp only [repN,List.cons_append,out,ih,← List.append_assoc (out s),
      rep_snoc (true::false::rep [false] a) n,rep]

theorem emit_sound (s : Stack) : decode (emit s) = out (expand s) := by
  induction s with
  | nil => rfl
  | cons p ss ih =>
    rcases p with ⟨a,k⟩
    simp only [emit,decode_append,ih,expand,out_repN,decode,List.append_nil]

def resetWord (st : Stack) (r : Word) : Word :=
  [⟨false,[],0⟩] ++ emit st ++ [⟨true,[false,true],0⟩] ++ r

theorem resetWord_sound (st : Stack) (r : Word) :
    decode (resetWord st r) = false::(out (expand st) ++ [true,false,true] ++ decode r) := by
  simp only [resetWord,decode_append,emit_sound,decode,rep,List.append_nil,
    List.cons_append,List.nil_append,List.append_assoc]

def pumpWord : Phase → List Bool
  | .a => [false,true,false]
  | .b => [true,false,false]
  | .e => [false,false,true]
  | .f => []

theorem pump_one (q : Phase) (hq : q ≠ .f) (ns : List Nat) (s : List Bool) :
    run0 table 3 (frame q ns (pumpWord q ++ s)) = some (frame q (1::ns) s) := by
  cases q <;> first | rfl | contradiction

theorem pump_many (q : Phase) (hq : q ≠ .f) (n : Nat) (ns : List Nat) (s : List Bool) :
    run0 table (3*n) (frame q ns (rep (pumpWord q) n ++ s)) =
      some (frame q (repN 1 n ++ ns) s) := by
  induction n generalizing ns with
  | zero => rfl
  | succ n ih =>
    have h := join0 (pump_one q hq ns (rep (pumpWord q) n ++ s)) (ih (1::ns))
    have hr : repN 1 n ++ 1::ns = repN 1 (n+1) ++ ns := by
      have h := congrArg (fun x : List Nat => x ++ ns) (repN_add 1 n 1).symm
      simpa only [repN,List.append_assoc,List.cons_append,List.nil_append] using h
    rw [hr] at h
    simpa only [rep,List.append_assoc,show 3+3*n=3*(n+1) by omega] using h

inductive COutcome where
  | reset (time : Nat) (stream : Word)
  | hole (time : Nat)
  | invalid
  deriving DecidableEq, Repr

def unpack : COutcome → Outcome
  | .reset t s => .reset t (decode s)
  | .hole t => .hole t
  | .invalid => .invalid

def cAdvance (k : Nat) : COutcome → COutcome
  | .reset t s => .reset (k+t) s
  | .hole t => .hole (k+t)
  | .invalid => .invalid

theorem unpack_advance (k : Nat) (o : COutcome) :
    unpack (cAdvance k o) = advance k (unpack o) := by cases o <;> rfl

inductive Action where
  | next (time : Nat) (q : Phase) (st : Stack) (s : Word)
  | done (o : COutcome)

def actionMeans (z : Z0) : Action → Prop
  | .next t q st s => run0 table t z = some (frame q (expand st) (decode s))
  | .done o => Means z (unpack o)

def readOne (q : Phase) (st : Stack) (s : Word) : Action :=
  let (b,r) := pop s
  match q,b with
  | .a,false => .next 1 .b st r
  | .a,true => match top st with
    | none => .done .invalid
    | some (a,ss) => .next 3 .a (push (a+1) 0 ss) r
  | .b,false => .done (.reset (cWeight st+5) (resetWord st r))
  | .b,true => .next 1 .e (push 1 0 st) r
  | .e,false => .next 1 .a st r
  | .e,true => .next 1 .f st r
  | .f,false => .next 1 .e (push 0 0 st) r
  | .f,true => .done (.hole 0)

theorem readOne_sound (q : Phase) (st : Stack) (s : Word) :
    actionMeans (frame q (expand st) (decode s)) (readOne q st s) := by
  have hp := pop_sound s
  generalize he : pop s = p at hp
  rcases p with ⟨b,r⟩
  obtain ⟨hb,hr⟩ := hp
  change (decode s).headD false = b at hb
  change (decode s).tail = decode r at hr
  cases q with
  | a =>
    cases b with
    | false =>
      simp only [readOne,he,actionMeans]
      rw [← hr]
      exact a0 (expand st) (decode s) hb
    | true =>
      cases ht : top st with
      | none => simp only [readOne,he,ht,actionMeans,unpack,Means]; trivial
      | some p =>
        rcases p with ⟨a,ss⟩
        have hx := top_sound st a ss ht
        simp only [readOne,he,ht,actionMeans,push_sound,repN,List.cons_append,List.nil_append]
        rw [← hr,hx]
        exact a1 a (expand ss) (decode s) hb
  | b =>
    cases b with
    | false =>
      simp only [readOne,he,actionMeans,unpack,Means,weight_sound,resetWord_sound]
      rw [← hr]
      exact b0 (expand st) (decode s) hb
    | true =>
      simp only [readOne,he,actionMeans,push_sound,repN,List.cons_append,List.nil_append]
      rw [← hr]
      exact b1 (expand st) (decode s) hb
  | e =>
    cases b with
    | false =>
      simp only [readOne,he,actionMeans]
      rw [← hr]
      exact e0 (expand st) (decode s) hb
    | true =>
      simp only [readOne,he,actionMeans]
      rw [← hr]
      exact e1 (expand st) (decode s) hb
  | f =>
    cases b with
    | false =>
      simp only [readOne,he,actionMeans,push_sound,repN,List.cons_append,List.nil_append]
      rw [← hr]
      exact f0 (expand st) (decode s) hb
    | true =>
      simp only [readOne,he,actionMeans,unpack,Means]
      exact ⟨frame .f (expand st) (decode s),rfl,rfl,by simpa only [frame,List.headD_cons] using hb⟩

def stepC (q : Phase) (st : Stack) (s : Word) : Action :=
  match s with
  | [] => readOne q st []
  | c::cs =>
    if q ≠ .f ∧ c.b::c.bs = pumpWord q then
      .next (3*(c.extra+1)) q (push 1 c.extra st) cs
    else readOne q st s

theorem stepC_sound (q : Phase) (st : Stack) (s : Word) :
    actionMeans (frame q (expand st) (decode s)) (stepC q st s) := by
  cases s with
  | nil => exact readOne_sound q st []
  | cons c cs =>
    by_cases h : q ≠ .f ∧ c.b::c.bs = pumpWord q
    · simp only [stepC,h,ite_true,actionMeans,decode,push_sound,h.2]
      exact pump_many q h.1 (c.extra+1) (expand st) (decode cs)
    · simp only [stepC,h,ite_false]
      exact readOne_sound q st (c::cs)

def scanC : Nat → Phase → Stack → Word → COutcome
  | 0,_,_,_ => .invalid
  | n+1,q,st,s =>
    match stepC q st s with
    | .done o => o
    | .next t q' st' s' => cAdvance t (scanC n q' st' s')

theorem scanC_sound (n : Nat) (q : Phase) (st : Stack) (s : Word) :
    Means (frame q (expand st) (decode s)) (unpack (scanC n q st s)) := by
  induction n generalizing q st s with
  | zero => trivial
  | succ n ih =>
    have h := stepC_sound q st s
    cases he : stepC q st s with
    | done o =>
      simpa only [scanC,he,actionMeans] using h
    | next t q' st' s' =>
      rw [he] at h
      simp only [actionMeans] at h
      simp only [scanC,he,unpack_advance]
      exact advance_sound h (ih q' st' s')

/-- Tail-recursive iteration, returning the precise time of the first hole. -/
def loop : Nat → Word → Nat → Option Nat
  | 0,_,_ => none
  | n+1,s,t =>
    match scanC 500 .a [] s with
    | .invalid => none
    | .hole k => some (t+k)
    | .reset k r => loop n r (t+k)

theorem loop_sound (n : Nat) (s : Word) (t v : Nat)
    (hstart : run0 table t ⟨0,[],[]⟩ = some (frame .a [] (decode s)))
    (h : loop n s t = some v) :
    ∃ z : Z0, run0 table v ⟨0,[],[]⟩ = some z ∧ z.q=5 ∧ z.l.headD false=true := by
  induction n generalizing s t with
  | zero => simp [loop] at h
  | succ n ih =>
    have hs := scanC_sound 500 .a [] s
    cases he : scanC 500 .a [] s with
    | invalid => simp [loop,he] at h
    | hole k =>
      simp only [loop,he,Option.some.injEq] at h
      simp only [he,unpack,Means] at hs
      obtain ⟨z,hz,hq,hl⟩ := hs
      exact ⟨z,h ▸ join0 hstart hz,hq,hl⟩
    | reset k r =>
      simp only [loop,he] at h
      simp only [he,unpack,Means] at hs
      exact ih r (t+k) (join0 hstart hs) h

def initial : Word := [⟨false,[true,false,true],0⟩]

#print axioms scanC_sound
#print axioms loop_sound
end BB6.Agent48LateF1
