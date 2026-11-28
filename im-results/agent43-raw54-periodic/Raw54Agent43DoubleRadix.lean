import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43Raw54.DoubleRadix
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def table : PartialMachine := FAR.fromCodes [7,18,11,5,13,21,14,16,2,15,24,13]
-- A0 1RB, A1 1LE, B0 1RC, B1 0RB, C0 0RD, C1 0RF,
-- D0 1LD, D1 0LE, E0 1LA, E1 1RD, F0 hole, F1 0RD.
def mark : List Bool := [false,true,true]
def ones : List Bool := [true,true]
def zeros : List Bool := [false,false]
def frame : List Bool := [false,false,true]
def leftWord : List Bool → List Bool
  | [] => []
  | b::w => false::b::leftWord w
def rightWord : List Bool → List Bool
  | [] => []
  | b::w => b::true::true::rightWord w
def endBit (e : Bool) : List Bool := if e then [true] else []
def sect (k : Nat) (w v : List Bool) (e : Bool) : Z0 :=
  ⟨4,leftWord w,rep ones k ++ mark ++ rightWord v ++ endBit e⟩

theorem entry : run0 table 9 ⟨0,[],[]⟩ = some (sect 0 [] [] true) := by decide +kernel

theorem leftCarry (L R : List Bool) (h : L.headD false = false) :
    run0 table 2 ⟨4,[false,true] ++ L,R⟩ = some ⟨4,L,ones ++ R⟩ := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> first | rfl | simp at h

theorem leftStart (L R : List Bool) :
    run0 table 2 ⟨4,[false,false] ++ L,R⟩ = some ⟨1,[true,true] ++ L,R⟩ := by rfl

theorem leftStartBlank (R : List Bool) :
    run0 table 2 ⟨4,[],R⟩ = some ⟨1,[true,true],R⟩ := by rfl

theorem bPair (L R : List Bool) :
    run0 table 2 ⟨1,[true] ++ L,[] ++ ones ++ R⟩ = some ⟨1,[true] ++ zeros ++ L,[] ++ R⟩ := by rfl

theorem bZero (L R : List Bool) :
    run0 table 8 ⟨1,true::L,mark ++ false::R⟩ = some ⟨4,false::L,mark ++ true::R⟩ := by rfl

theorem bOne (L R : List Bool) :
    run0 table 5 ⟨1,true::L,mark ++ true::R⟩ = some ⟨4,frame ++ false::L,false::R⟩ := by rfl

theorem bEnd (L : List Bool) :
    run0 table 8 ⟨1,true::L,mark⟩ = some ⟨4,false::L,mark ++ [true]⟩ := by rfl

theorem scanZero (L R : List Bool) :
    run0 table 10 ⟨4,frame ++ L,mark ++ false::R⟩ = some ⟨4,mark ++ L,mark ++ true::R⟩ := by rfl

theorem scanOne (L R : List Bool) :
    run0 table 7 ⟨4,frame ++ L,mark ++ true::R⟩ = some ⟨4,frame ++ mark ++ L,false::R⟩ := by rfl

theorem scanEnd (L : List Bool) :
    run0 table 10 ⟨4,frame ++ L,mark⟩ = some ⟨4,mark ++ L,mark ++ [true]⟩ := by rfl

theorem scanBlank (L : List Bool) :
    run0 table 8 ⟨4,frame ++ L,[false]⟩ = some ⟨4,mark ++ L,mark⟩ := by rfl

theorem popTrip (L R : List Bool) (h : L.headD false = false) :
    run0 table 7 ⟨4,mark ++ L,R⟩ = some ⟨4,L,mark ++ R⟩ := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> first | rfl | simp at h

theorem left_head (w : List Bool) : (leftWord w).headD false = false := by cases w <;> rfl

theorem rep_head (j : Nat) (L : List Bool) (h : L.headD false = false) :
    (rep mark j ++ L).headD false = false := by cases j <;> first | exact h | rfl

theorem drain (j : Nat) (L R : List Bool) (h : L.headD false = false) :
    run0 table (7*j) ⟨4,rep mark j ++ L,R⟩ = some ⟨4,L,rep mark j ++ R⟩ := by
  induction j generalizing R with
  | zero => simp [rep,run0]
  | succ j ih =>
    have h1 := popTrip (rep mark j ++ L) R (rep_head j L h)
    have h2 := ih (mark ++ R)
    rw [show 7*(j+1)=7+7*j by omega]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep mark j) mark R,rep_snoc] using join0 h1 h2

theorem leftZeros (k : Nat) (w : List Bool) :
    leftWord (List.replicate k false ++ true::w) = false :: (rep zeros k ++ true::leftWord w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.cons_append,leftWord,rep,zeros,ih,List.cons_append,List.nil_append]

theorem rightZeros (j : Nat) (v : List Bool) :
    rightWord (List.replicate j false ++ v) = rep mark j ++ rightWord v := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,List.cons_append,rightWord,rep,mark,ih,List.cons_append,List.nil_append]

theorem finish (j : Nat) (w v : List Bool) (e : Bool) :
    run0 table (7*j) ⟨4,rep mark j ++ leftWord w,mark ++ rightWord v ++ endBit e⟩ =
      some (sect 0 w (List.replicate j false ++ v) e) := by
  have h := drain j (leftWord w) (mark ++ rightWord v ++ endBit e) (left_head w)
  simpa only [sect,rep,rightZeros,List.nil_append,List.append_assoc,← List.append_assoc (rep mark j) mark,rep_snoc] using h

theorem returnScan (v : List Bool) (e : Bool) (j : Nat) (w : List Bool) :
    ∃ n, 0 < n ∧ ∃ v' e', run0 table n
      ⟨4,frame ++ rep mark j ++ leftWord w,mark ++ rightWord v ++ endBit e⟩ =
        some (sect 0 w v' e') := by
  induction v generalizing j with
  | nil =>
    cases e with
    | false =>
      have h1 := scanEnd (rep mark j ++ leftWord w)
      have h2 := finish (j+1) w [] true
      refine ⟨10+7*(j+1),by omega,List.replicate (j+1) false ++ [],true,?_⟩
      simpa only [rightWord,endBit,ite_false,ite_true,Bool.false_eq_true,List.append_nil,List.nil_append,rep,List.append_assoc] using join0 h1 h2
    | true =>
      have h1 := scanOne (rep mark j ++ leftWord w) []
      have h2 := scanBlank (rep mark (j+1) ++ leftWord w)
      have h3 := finish (j+2) w [] false
      have h1' : run0 table 7 ⟨4,frame ++ rep mark j ++ leftWord w,mark ++ rightWord [] ++ endBit true⟩ =
        some ⟨4,frame ++ (rep mark (j+1) ++ leftWord w),[false]⟩ := by
        simpa only [rightWord,endBit,ite_true,List.append_nil,rep,List.append_assoc] using h1
      have h2' : run0 table 8 ⟨4,frame ++ (rep mark (j+1) ++ leftWord w),[false]⟩ =
        some ⟨4,rep mark (j+2) ++ leftWord w,mark ++ rightWord [] ++ endBit false⟩ := by
        simpa only [rightWord,endBit,Bool.false_eq_true,ite_false,List.append_nil,List.nil_append,rep,List.append_assoc] using h2
      exact ⟨7+8+7*(j+2),by omega,List.replicate (j+2) false ++ [],false,join0 (join0 h1' h2') h3⟩
  | cons b v ih =>
    cases b with
    | false =>
      have h1 := scanZero (rep mark j ++ leftWord w) ([true,true] ++ rightWord v ++ endBit e)
      have h2 := finish (j+1) w (true::v) e
      have h1' : run0 table 10 ⟨4,frame ++ rep mark j ++ leftWord w,mark ++ rightWord (false::v) ++ endBit e⟩ =
        some ⟨4,rep mark (j+1) ++ leftWord w,mark ++ rightWord (true::v) ++ endBit e⟩ := by
        simpa only [rightWord,List.cons_append,List.nil_append,rep,List.append_assoc] using h1
      exact ⟨10+7*(j+1),by omega,List.replicate (j+1) false ++ true::v,e,join0 h1' h2⟩
    | true =>
      obtain ⟨n,hn,v',e',hr⟩ := ih (j+1)
      have h1 := scanOne (rep mark j ++ leftWord w) ([true,true] ++ rightWord v ++ endBit e)
      have h1' : run0 table 7 ⟨4,frame ++ rep mark j ++ leftWord w,mark ++ rightWord (true::v) ++ endBit e⟩ =
        some ⟨4,frame ++ rep mark (j+1) ++ leftWord w,mark ++ rightWord v ++ endBit e⟩ := by
        simpa only [rightWord,mark,List.cons_append,List.nil_append,rep,List.append_assoc] using h1
      exact ⟨7+n,by omega,v',e',join0 h1' hr⟩

theorem returnB (k : Nat) (w v : List Bool) (e : Bool) :
    ∃ n, 0 < n ∧ ∃ v' e', run0 table n
      ⟨1,true :: (rep zeros k ++ true::leftWord w),mark ++ rightWord v ++ endBit e⟩ =
        some (sect 0 (List.replicate k false ++ true::w) v' e') := by
  let w' := List.replicate k false ++ true::w
  let L := rep zeros k ++ true::leftWord w
  have hL : leftWord w' = false::L := leftZeros k w
  cases v with
  | nil =>
    cases e with
    | false =>
      refine ⟨8,by decide,[],true,?_⟩
      have h := bEnd L
      simpa only [sect,rep,rightWord,endBit,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.append_nil,w',hL] using h
    | true =>
      have h1 := bOne L []
      have h2 := scanBlank (leftWord w')
      have h3 := finish 1 w' [] false
      have h1' : run0 table 5 ⟨1,true::L,mark ++ rightWord [] ++ endBit true⟩ = some ⟨4,frame ++ leftWord w',[false]⟩ := by
        simpa only [rightWord,endBit,ite_true,List.append_nil,hL] using h1
      have h2' : run0 table 8 ⟨4,frame ++ leftWord w',[false]⟩ = some ⟨4,rep mark 1 ++ leftWord w',mark ++ rightWord [] ++ endBit false⟩ := by
        simpa only [rep,rightWord,endBit,Bool.false_eq_true,ite_false,List.append_nil,List.nil_append] using h2
      exact ⟨5+8+7*1,by decide,List.replicate 1 false ++ [],false,join0 (join0 h1' h2') h3⟩
  | cons b v =>
    cases b with
    | false =>
      refine ⟨8,by decide,true::v,e,?_⟩
      have h := bZero L ([true,true] ++ rightWord v ++ endBit e)
      change run0 table 8 ⟨1,true::L,mark ++ rightWord (false::v) ++ endBit e⟩ = some (sect 0 w' (true::v) e)
      simpa only [sect,rep,rightWord,List.cons_append,List.nil_append,List.append_assoc,hL] using h
    | true =>
      obtain ⟨n,hn,v',e',hr⟩ := returnScan v e 0 w'
      have h1 := bOne L ([true,true] ++ rightWord v ++ endBit e)
      have h1' : run0 table 5 ⟨1,true::L,mark ++ rightWord (true::v) ++ endBit e⟩ =
        some ⟨4,frame ++ rep mark 0 ++ leftWord w',mark ++ rightWord v ++ endBit e⟩ := by
        simpa only [rightWord,mark,List.cons_append,List.nil_append,rep,List.append_nil,List.append_assoc,hL] using h1
      exact ⟨5+n,by omega,v',e',join0 h1' hr⟩

theorem total (k : Nat) (w v : List Bool) (e : Bool) :
    ∃ n, 0 < n ∧ ∃ k' w' v' e', run0 table n (sect k w v e) = some (sect k' w' v' e') := by
  have fromB : ∀ w0 : List Bool, ∃ n, 0 < n ∧ ∃ v' e',
    run0 table n ⟨1,[true,true] ++ leftWord w0,rep ones k ++ mark ++ rightWord v ++ endBit e⟩ =
      some (sect 0 (List.replicate k false ++ true::w0) v' e') := by
    intro w0
    obtain ⟨n,hn,v',e',hr⟩ := returnB k w0 v e
    have hs := sweepR table 1 [true] [] ones zeros 2 bPair k (true::leftWord w0) (mark ++ rightWord v ++ endBit e)
    have hs' : run0 table (2*k) ⟨1,[true,true] ++ leftWord w0,rep ones k ++ mark ++ rightWord v ++ endBit e⟩ =
      some ⟨1,true::(rep zeros k ++ true::leftWord w0),mark ++ rightWord v ++ endBit e⟩ := by
      simpa only [List.nil_append,List.singleton_append,List.append_assoc,List.cons_append] using hs
    exact ⟨2*k+n,by omega,v',e',join0 hs' hr⟩
  cases w with
  | nil =>
    obtain ⟨n,hn,v',e',hr⟩ := fromB []
    have h := leftStartBlank (rep ones k ++ mark ++ rightWord v ++ endBit e)
    exact ⟨2+n,by omega,0,List.replicate k false ++ [true],v',e',join0 h hr⟩
  | cons b w =>
    cases b with
    | false =>
      obtain ⟨n,hn,v',e',hr⟩ := fromB w
      have h := leftStart (leftWord w) (rep ones k ++ mark ++ rightWord v ++ endBit e)
      exact ⟨2+n,by omega,0,List.replicate k false ++ true::w,v',e',join0 h hr⟩
    | true =>
      have h := leftCarry (leftWord w) (rep ones k ++ mark ++ rightWord v ++ endBit e) (left_head w)
      refine ⟨2,by decide,k+1,w,v,e,?_⟩
      simpa only [sect,leftWord,rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ n, ∃ t, n ≤ t ∧ ∃ k w v e, run0 table t ⟨0,[],[]⟩ = some (sect k w v e) := by
    intro n
    induction n with
    | zero => exact ⟨9,by decide,0,[],[],true,entry⟩
    | succ n ih =>
      obtain ⟨t,ht,k,w,v,e,h⟩ := ih
      obtain ⟨d,hd,k',w',v',e',hr⟩ := total k w v e
      exact ⟨t+d,by omega,k',w',v',e',join0 h hr⟩
  intro n
  obtain ⟨t,ht,k,w,v,e,hr⟩ := live n
  have hz : (zrun table t start).map project = some (sect k w v e) := (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)
#print axioms total
#print axioms never
#print axioms cover
end BB6.Agent43Raw54.DoubleRadix
