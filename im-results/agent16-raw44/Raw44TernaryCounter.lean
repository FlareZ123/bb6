import Agent46CounterCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44Ternary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent31Pump.Auto

inductive Digit where
  | zero | one | two
  deriving DecidableEq, Repr

structure Shape where
  q : Fin 6
  left : List Bool
  pre : List Bool
  zero : List Bool
  one : List Bool
  two : List Bool
  high1 : List Bool
  high2 : List Bool
  extend1 : Bool
  deriving DecidableEq, Repr

def Shape.word (s : Shape) : Digit → List Bool
  | .zero => s.zero
  | .one => s.one
  | .two => s.two

def encode (s : Shape) : List Digit → List Bool
  | [] => []
  | b::bs => s.word b ++ encode s bs

theorem encode_append (s : Shape) (a b : List Digit) : encode s (a++b) = encode s a ++ encode s b := by
  induction a with
  | nil => rfl
  | cons d ds ih => simp [encode,ih,List.append_assoc]

theorem encode_rep (s : Shape) (b : Digit) (k : Nat) :
    encode s (List.replicate k b) = rep (s.word b) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,encode,rep,ih]

theorem split_twos (bs : List Digit) : ∃ k,
    bs = List.replicate k .two ∨
    (∃ rest, bs = List.replicate k .two ++ .zero::rest) ∨
    (∃ rest, bs = List.replicate k .two ++ .one::rest) := by
  induction bs with
  | nil => exact ⟨0,Or.inl rfl⟩
  | cons b bs ih =>
    cases b with
    | zero => exact ⟨0,Or.inr (Or.inl ⟨bs,rfl⟩)⟩
    | one => exact ⟨0,Or.inr (Or.inr ⟨bs,rfl⟩)⟩
    | two =>
      obtain ⟨k,h⟩ := ih
      refine ⟨k+1,?_⟩
      rcases h with h|⟨r,h⟩|⟨r,h⟩
      · exact Or.inl (by simp [List.replicate_succ,h])
      · exact Or.inr (Or.inl ⟨r,by simp [List.replicate_succ,h]⟩)
      · exact Or.inr (Or.inr ⟨r,by simp [List.replicate_succ,h]⟩)

def high (s : Shape) (h : Bool) := if h then s.high2 else s.high1

def overflow (s : Shape) (h : Bool) : List Digit := if h || s.extend1 then [.zero] else []

def frame (s : Shape) (bs : List Digit) (h : Bool) : Z0 :=
  ⟨s.q,s.left,s.pre++encode s bs++high s h⟩

def param (s : Shape) (r : Word) : PZ := ⟨s.q,.lit s.left,r⟩

def normal0 (s : Shape) (d : Digit) := param s (.lit (s.pre ++ s.word d))
def normalS (s : Shape) (out : Bool) (d : Digit) :=
  let w := if out then s.zero else s.two
  param s (.periodic (s.pre++w) w (.lit (s.word d)))
def overWord (s : Shape) (h out : Bool) : List Bool :=
  if out then encode s (overflow s h) ++ high s (!h) else high s h
def over0 (s : Shape) (h out : Bool) := param s (.lit (s.pre ++ overWord s h out))
def overS (s : Shape) (h out : Bool) :=
  let w := if out then s.zero else s.two
  param s (.periodic (s.pre++w) w (.lit (overWord s h out)))

structure Cert where
  shape : Shape
  entry : Nat
  seed : List Digit
  seedHigh : Bool
  zero0 : Counter.Macro
  zeroS : Counter.Macro
  one0 : Counter.Macro
  oneS : Counter.Macro
  high10 : Counter.Macro
  high1S : Counter.Macro
  high20 : Counter.Macro
  high2S : Counter.Macro
  deriving DecidableEq, Repr

def check (p : PartialMachine) (c : Cert) : Bool :=
  decide (run0 p c.entry ⟨0,[],[]⟩ = some (frame c.shape c.seed c.seedHigh)) &&
  Counter.checkOpen p (normal0 c.shape .zero) (normal0 c.shape .one) c.zero0 &&
  Counter.checkOpen p (normalS c.shape false .zero) (normalS c.shape true .one) c.zeroS &&
  Counter.checkOpen p (normal0 c.shape .one) (normal0 c.shape .two) c.one0 &&
  Counter.checkOpen p (normalS c.shape false .one) (normalS c.shape true .two) c.oneS &&
  Counter.checkClosed p (over0 c.shape false false) (over0 c.shape false true) c.high10 &&
  Counter.checkClosed p (overS c.shape false false) (overS c.shape false true) c.high1S &&
  Counter.checkClosed p (over0 c.shape true false) (over0 c.shape true true) c.high20 &&
  Counter.checkClosed p (overS c.shape true false) (overS c.shape true true) c.high2S

private theorem ordinary (p : PartialMachine) (s : Shape) (d e : Digit)
    (m0 mS : Counter.Macro)
    (h0 : Counter.checkOpen p (normal0 s d) (normal0 s e) m0 = true)
    (hS : Counter.checkOpen p (normalS s false d) (normalS s true e) mS = true)
    (k : Nat) (rest : List Digit) (h : Bool) :
    ∃ t, 0 < t ∧ run0 p t (frame s (List.replicate k .two ++ d::rest) h) =
      some (frame s (List.replicate k .zero ++ e::rest) h) := by
  cases k with
  | zero =>
    obtain ⟨ht,hr⟩ := Counter.open_sound p _ _ _ h0 0 (encode s rest++high s h)
    exact ⟨_,ht,by simpa [normal0,param,OpenRight.attachZ_eval,Word.eval,frame,rep,encode,List.append_assoc] using hr⟩
  | succ k =>
    obtain ⟨ht,hr⟩ := Counter.open_sound p _ _ _ hS k (encode s rest++high s h)
    exact ⟨_,ht,by simpa [normalS,param,OpenRight.attachZ_eval,Word.eval,frame,encode_append,encode_rep,rep,encode,Shape.word,List.append_assoc] using hr⟩

private theorem carry (p : PartialMachine) (s : Shape) (h : Bool)
    (m0 mS : Counter.Macro)
    (h0 : Counter.checkClosed p (over0 s h false) (over0 s h true) m0 = true)
    (hS : Counter.checkClosed p (overS s h false) (overS s h true) mS = true)
    (k : Nat) : ∃ t, 0 < t ∧ run0 p t (frame s (List.replicate k .two) h) =
      some (frame s (List.replicate k .zero ++ overflow s h) (!h)) := by
  cases k with
  | zero =>
    obtain ⟨ht,hr⟩ := Counter.closed_sound p _ _ _ h0 0
    exact ⟨_,ht,by simpa [over0,overWord,param,PZ.eval,Word.eval,frame,rep,encode,List.append_assoc] using hr⟩
  | succ k =>
    obtain ⟨ht,hr⟩ := Counter.closed_sound p _ _ _ hS k
    exact ⟨_,ht,by simpa [overS,overWord,param,PZ.eval,Word.eval,frame,encode_append,encode_rep,rep,encode,Shape.word,List.append_assoc] using hr⟩

theorem live_step (p : PartialMachine) (c : Cert) (hc : check p c = true)
    (bs : List Digit) (h : Bool) :
    ∃ t bs' h', 0 < t ∧ run0 p t (frame c.shape bs h) = some (frame c.shape bs' h') := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,hz0⟩,hzS⟩,ho0⟩,hoS⟩,hh10⟩,hh1S⟩,hh20⟩,hh2S⟩ := hc
  obtain ⟨k,hh⟩ := split_twos bs
  rcases hh with rfl|⟨rest,rfl⟩|⟨rest,rfl⟩
  · cases h
    · obtain ⟨t,ht,hr⟩ := carry p c.shape false _ _ hh10 hh1S k
      exact ⟨t,_,_,ht,hr⟩
    · obtain ⟨t,ht,hr⟩ := carry p c.shape true _ _ hh20 hh2S k
      exact ⟨t,_,_,ht,hr⟩
  · obtain ⟨t,ht,hr⟩ := ordinary p c.shape .zero .one _ _ hz0 hzS k rest h
    exact ⟨t,_,_,ht,hr⟩
  · obtain ⟨t,ht,hr⟩ := ordinary p c.shape .one .two _ _ ho0 hoS k rest h
    exact ⟨t,_,_,ht,hr⟩

theorem never (p : PartialMachine) (c : Cert) (hc : check p c = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have first : run0 p c.entry ⟨0,[],[]⟩ = some (frame c.shape c.seed c.seedHigh) := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1.1.1.1
  have arbitrary : ∀ k : Nat, ∃ t bs h, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some (frame c.shape bs h) := by
    intro k
    induction k with
    | zero => exact ⟨c.entry,c.seed,c.seedHigh,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,bs,h,ht,hr⟩ := ih
      obtain ⟨d,bs',h',hd,hstep⟩ := live_step p c hc bs h
      exact ⟨t+d,bs',h',by omega,join0 hr hstep⟩
  intro n
  obtain ⟨t,bs,h,ht,hr⟩ := arbitrary n
  have hz : (zrun p t start).map project = some (frame c.shape bs h) :=
    (run_project p t start).trans hr
  cases hrun : zrun p t start with
  | none => simp [hrun] at hz
  | some z =>
    have H := zrun_sound p m hm t start z hrun
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms live_step
#print axioms never
end BB6.Agent16Raw44Ternary
