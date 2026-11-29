import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38Raw44B10LBTokenCounter
open BB6Coverage BB6Coverage.Agent31Pump
open Lean in
local macro "bits" s:str : term => do
  let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else if c == '0' then `(false) else Macro.throwError "bad bit"
  let xs := xs.toArray
  `([$[$xs],*])
inductive Kind | m212 | m215 | m217 | m218 deriving DecidableEq, Repr

def table (k : Kind) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => none
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some (match k with
    | .m212 => ⟨true,false,0⟩
    | .m215 => ⟨true,false,3⟩
    | .m217 => ⟨true,false,3⟩
    | .m218 => ⟨true,false,5⟩))
  | 5,true => some (some (match k with
    | .m212 => ⟨true,false,3⟩
    | .m215 => ⟨false,false,0⟩
    | .m217 => ⟨true,false,3⟩
    | .m218 => ⟨false,false,0⟩))
  | _,_ => none
inductive Tok | O | I | U deriving DecidableEq, Repr

def code : Tok → List Bool
  | .O => bits "00"
  | .I => bits "111111"
  | .U => bits "111000"

def enc : List Tok → List Bool
  | [] => []
  | t::ts => code t ++ enc ts

inductive Phase | zero | one | short deriving DecidableEq, Repr

def frame : Phase → List Bool
  | .zero => bits "000"
  | .one => bits "100"
  | .short => bits "1"

def aConf (s : Phase) (L : List Bool) (w : List Tok) : Z0 := ⟨0,bits "110111" ++ L, frame s ++ enc w⟩
def bConf (L : List Bool) (w : List Tok) : Z0 := ⟨1,bits "11111" ++ L, enc w⟩
def home (w : List Tok) : Z0 := ⟨1,[],bits "000000000" ++ enc w⟩

def nilCost (k : Kind) (s : Phase) : Nat := match k,s with
  | .m212,.zero => 25
  | .m212,_ => 23
  | .m217,_ => 23
  | _,.zero => 23
  | _,_ => 25

def iCost (k : Kind) (s : Phase) : Nat := match k,s with
  | .m212,.zero => 26
  | .m212,.one => 24
  | .m212,.short => 30
  | .m217,.zero => 24
  | .m217,.one => 24
  | .m217,.short => 30
  | _,.zero => 26
  | _,.one => 28
  | _,.short => 36

def uCost (k : Kind) (s : Phase) : Nat := match k,s with
  | .m212,.zero => 16
  | .m212,.one => 14
  | .m212,.short => 20
  | .m217,.zero => 14
  | .m217,.one => 14
  | .m217,.short => 20
  | _,.zero => 14
  | _,.one => 16
  | _,.short => 24

def iPush (s : Phase) : List Bool := match s with
  | .short => bits "111111"
  | _ => bits "11011111"

def uPush (s : Phase) : List Bool := match s with
  | .short => bits "1111"
  | _ => bits "011111"

def iReturn (s : Phase) : List Tok := match s with
  | .short => [.O,.O,.O]
  | _ => [.U,.O]

def uReturn (s : Phase) : List Tok := match s with
  | .short => [.O,.O]
  | _ => [.U]

def iRetCost (s : Phase) : Nat := if s == .short then 6 else 12
def uRetCost (s : Phase) : Nat := if s == .short then 4 else 10

theorem nilRule (k : Kind) (s : Phase) (L : List Bool) :
  run0 (table k) (nilCost k s) (aConf s L []) = some (bConf L [.I]) := by
  cases k <;> cases s <;> rfl

theorem zeroRule0 (k : Kind) (L R : List Bool) :
  run0 (table k) (nilCost k .zero) ⟨0,bits "110111"++L,bits "00000"++R⟩ = some ⟨1,bits "11111"++L,bits "111111"++R⟩ := by
  cases k <;> rfl

theorem zeroRule1 (k : Kind) (L R : List Bool) :
  run0 (table k) (nilCost k .one) ⟨0,bits "110111"++L,bits "10000"++R⟩ = some ⟨1,bits "11111"++L,bits "111111"++R⟩ := by
  cases k <;> rfl

theorem iRule (k : Kind) (s : Phase) (L R : List Bool) :
  run0 (table k) (iCost k s) ⟨0,bits "110111"++L,frame s++code .I++R⟩ =
    some ⟨0,bits "110111"++iPush s++L,frame .short++R⟩ := by
  cases k <;> cases s <;> rfl

theorem uRule (k : Kind) (s : Phase) (L R : List Bool) :
  run0 (table k) (uCost k s) ⟨0,bits "110111"++L,frame s++code .U++R⟩ =
    some ⟨0,bits "110111"++uPush s++L,frame .zero++R⟩ := by
  cases k <;> cases s <;> rfl

theorem iBack (k : Kind) (s : Phase) (L R : List Bool) :
  run0 (table k) (iRetCost s) ⟨1,bits "11111"++iPush s++L,R⟩ =
    some ⟨1,bits "11111"++L,enc (iReturn s)++R⟩ := by
  cases k <;> cases s <;> rfl

theorem uBack (k : Kind) (s : Phase) (L R : List Bool) :
  run0 (table k) (uRetCost s) ⟨1,bits "11111"++uPush s++L,R⟩ =
    some ⟨1,bits "11111"++L,enc (uReturn s)++R⟩ := by
  cases k <;> cases s <;> rfl

theorem enc_append (u v : List Tok) : enc (u++v) = enc u ++ enc v := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [enc,ih,List.append_assoc]

/-- Arbitrary words in the three-token alphabet are closed under the scan/return macro.
The induction is on the unread token word, including both possible scan frames. -/
theorem scan (k : Kind) (w : List Tok) (L : List Bool) (s : Phase) :
    ∃ t v, 0<t ∧ run0 (table k) t (aConf s L w) = some (bConf L v) := by
  induction w generalizing L s with
  | nil => exact ⟨nilCost k s,[.I],by cases k <;> cases s <;> decide,nilRule k s L⟩
  | cons x xs ih =>
    cases x with
    | O =>
      cases s with
      | zero => exact ⟨nilCost k .zero,.I::xs,by cases k <;> decide,by simpa [aConf,bConf,frame,enc,code,List.append_assoc] using zeroRule0 k L (enc xs)⟩
      | one => exact ⟨nilCost k .one,.I::xs,by cases k <;> decide,by simpa [aConf,bConf,frame,enc,code,List.append_assoc] using zeroRule1 k L (enc xs)⟩
      | short =>
        obtain ⟨t,v,hp,h⟩ := ih L .one
        exact ⟨t,v,hp,by simpa [aConf,frame,enc,code,List.append_assoc] using h⟩
    | I =>
      obtain ⟨t,v,hp,h⟩ := ih (iPush s ++ L) .short
      have h1 : run0 (table k) (iCost k s) (aConf s L (.I::xs)) = some (aConf .short (iPush s ++ L) xs) := by
        simpa [aConf,enc,List.append_assoc] using iRule k s L (enc xs)
      have h2 : run0 (table k) (iRetCost s) (bConf (iPush s ++ L) v) = some (bConf L (iReturn s ++ v)) := by
        simpa [bConf,enc_append,List.append_assoc] using iBack k s L (enc v)
      exact ⟨iCost k s+t+iRetCost s,iReturn s++v,by omega,join0 (join0 h1 h) h2⟩
    | U =>
      obtain ⟨t,v,hp,h⟩ := ih (uPush s ++ L) .zero
      have h1 : run0 (table k) (uCost k s) (aConf s L (.U::xs)) = some (aConf .zero (uPush s ++ L) xs) := by
        simpa [aConf,enc,List.append_assoc] using uRule k s L (enc xs)
      have h2 : run0 (table k) (uRetCost s) (bConf (uPush s ++ L) v) = some (bConf L (uReturn s ++ v)) := by
        simpa [bConf,enc_append,List.append_assoc] using uBack k s L (enc v)
      exact ⟨uCost k s+t+uRetCost s,uReturn s++v,by omega,join0 (join0 h1 h) h2⟩

def bootCost : Kind → Nat | .m217 => 72 | _ => 76

theorem boot (k : Kind) (R : List Bool) :
  run0 (table k) (bootCost k) ⟨1,[],bits "000000000"++R⟩ = some ⟨0,bits "1101111111",bits "100"++R⟩ := by
  cases k <;> rfl

theorem finish (k : Kind) (R : List Bool) :
  run0 (table k) 9 ⟨1,bits "111111111",R⟩ = some ⟨1,[],bits "000000000"++R⟩ := by
  cases k <;> rfl

theorem advance (k : Kind) (w : List Tok) :
  ∃ t v, 0<t ∧ run0 (table k) t (home w) = some (home v) := by
  obtain ⟨t,v,hp,h⟩ := scan k w (bits "1111") .one
  have h1 : run0 (table k) (bootCost k) (home w) = some (aConf .one (bits "1111") w) := by
    simpa [home,aConf,frame] using boot k (enc w)
  have h2 : run0 (table k) 9 (bConf (bits "1111") v) = some (home v) := by
    simpa [bConf,home] using finish k (enc v)
  exact ⟨bootCost k+t+9,v,by omega,join0 (join0 h1 h) h2⟩

def entryCost : Kind → Nat | .m212 => 174 | .m217 => 164 | _ => 170

theorem entry (k : Kind) : run0 (table k) (entryCost k) ⟨0,[],[]⟩ = some (home [.O,.O,.I]) := by
  cases k <;> decide

theorem never (k : Kind) (m : Machine) (hm : compatible (table k) m) : NeverHalts m := by
  have arbitrary : ∀ n, ∃ t w, n ≤ t ∧ run0 (table k) t ⟨0,[],[]⟩ = some (home w) := by
    intro n
    induction n with
    | zero => exact ⟨entryCost k,[.O,.O,.I],by omega,entry k⟩
    | succ n ih =>
      obtain ⟨t,w,ht,hr⟩ := ih
      obtain ⟨u,v,hu,hs⟩ := advance k w
      exact ⟨t+u,v,by omega,join0 hr hs⟩
  intro n
  obtain ⟨t,w,ht,hr⟩ := arbitrary n
  open BB6Coverage.Agent50Zipper in
  have hz : (zrun (table k) t start).map project = some (home w) := (run_project (table k) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table k) t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table k) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent38Raw44B10LBTokenCounter
