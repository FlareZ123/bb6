import PaddedMacroCounter
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.Grammar
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6Coverage.Agent50Zipper

def p : PartialMachine := FAR.fromCodes [7,12,11,17,13,24,14,16,2,23,5,1]
-- C1-hole: 1RB0LD_1RC0RE_0RD---_1LD0LE_1LA1RF_0RB0RA.

abbrev X : List Bool := [true]
abbrev Y : List Bool := [false,true,false,true]
abbrev ZB : List Bool := [false,true,false,false,true,false,true]
abbrev T : List Bool := [false,true]
abbrev M : List Bool := [true,false,true]
abbrev N : List Bool := [true]
abbrev O : List Bool := [false]
abbrev ones2 : List Bool := [true,true,false]
abbrev ones3 : List Bool := [true,true,true,false]

def pair (b : Bool) : List Bool := if b then [true,false,true,true,false] else [true,false,true,false]
def pairs : List Bool → List Bool
  | [] => []
  | b::bs => pair b ++ pairs bs
inductive Tok | y | x | z (k : Nat)
  deriving DecidableEq, Repr

def token : Tok → List Bool
  | .y => Y
  | .x => X
  | .z k => ZB ++ rep Y k ++ T

def word : List Tok → List Bool
  | [] => []
  | t::ts => token t ++ word ts

theorem word_append (a b : List Tok) : word (a++b) = word a++word b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append,word,ih,List.append_assoc]

def Adv (L R U V : List Bool) : Prop := ∃ n, 0<n ∧ run0 p n ⟨0,L,R⟩ = some ⟨0,U,V⟩

theorem trans {L R U V W S : List Bool} (h : Adv L R U V) (g : Adv U V W S) : Adv L R W S := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem a3 (L R : List Bool) : Adv (false::L) ([true,false]++R) (false::true::L) (true::R) := ⟨3,by decide,by rfl⟩
theorem a6 (L R : List Bool) : Adv (false::L) ([true,true,false,true,false]++R) (false::(Y++L)) (true::R) := ⟨6,by decide,by rfl⟩
theorem a9 (L R : List Bool) : Adv (false::L) ([true,true,false,true,true,false,true,false]++R) (false::(ZB++L)) (true::R) := ⟨9,by decide,by rfl⟩
theorem a4 (L R : List Bool) : Adv (false::L) (ones3++R) (false::(Y++L)) R := ⟨4,by decide,by rfl⟩
theorem b5 (L R : List Bool) : Adv ([true,false,false,true,false]++L) R L (pair true++R) := ⟨5,by decide,by rfl⟩
theorem b4 (L R : List Bool) : Adv ([true,false,true,false]++L) R L (pair false++R) := ⟨4,by decide,by rfl⟩
theorem b7 (L R : List Bool) : Adv ([true,false,true,true]++L) R (false::(T++L)) (true::R) := ⟨7,by decide,by rfl⟩
theorem a17 (L R : List Bool) : Adv (false::L) (List.replicate 7 false++R) ([true,false,false,true]++L) ([true,false,true,true]++R) := ⟨17,by decide,by rfl⟩

-- Forward sweep. The last right pair is fixed to (1,2). The second
-- statement is the carry mode with a leading run of two ones.
theorem forward (ps : List Bool) :
    (∀ W R : List Bool, ∃ ts, Adv (false::W) (pairs ps++pair true++R) (false::(Y++word ts++W)) R) ∧
    (∀ W R : List Bool, ∃ ts, Adv (false::W) (ones2++pairs ps++pair true++R) (false::(Y++word ts++W)) R) := by
  induction ps with
  | nil =>
    constructor
    · intro W R
      refine ⟨[.x],?_⟩
      exact trans (a3 W ([true,true,false]++R)) (a4 (X++W) R)
    · intro W R
      refine ⟨[.y],?_⟩
      exact trans (a6 W ([true,true,false]++R)) (a4 (Y++W) R)
  | cons b ps ih =>
    constructor
    · intro W R
      cases b with
      | false =>
        obtain ⟨ts,h⟩ := ih.2 (X++W) R
        refine ⟨ts++[.x],?_⟩
        have g := trans (a3 W ([true,false]++pairs ps++pair true++R)) h
        simpa only [pairs,pair,List.append_assoc,word_append,word,token,List.append_nil,List.cons_append,List.nil_append,Bool.false_eq_true,ite_false,ite_true] using g
      | true =>
        obtain ⟨ts,h⟩ := ih.1 (Y++X++W) R
        refine ⟨ts++[.y,.x],?_⟩
        have g := trans (trans (a3 W ([true,true,false]++pairs ps++pair true++R)) (a4 (X++W) (pairs ps++pair true++R))) h
        simpa only [pairs,pair,List.append_assoc,word_append,word,token,List.append_nil,List.cons_append,List.nil_append,Bool.false_eq_true,ite_false,ite_true] using g
    · intro W R
      cases b with
      | false =>
        obtain ⟨ts,h⟩ := ih.2 (Y++W) R
        refine ⟨ts++[.y],?_⟩
        have g := trans (a6 W ([true,false]++pairs ps++pair true++R)) h
        simpa only [pairs,pair,List.append_assoc,word_append,word,token,List.append_nil,List.cons_append,List.nil_append,Bool.false_eq_true,ite_false,ite_true] using g
      | true =>
        obtain ⟨ts,h⟩ := ih.1 (Y++Y++W) R
        refine ⟨ts++[.y,.y],?_⟩
        have g := trans (trans (a6 W ([true,true,false]++pairs ps++pair true++R)) (a4 (Y++W) (pairs ps++pair true++R))) h
        simpa only [pairs,pair,List.append_assoc,word_append,word,token,List.append_nil,List.cons_append,List.nil_append,Bool.false_eq_true,ite_false,ite_true] using g

abbrev second (b : Bool) : List Bool := if b then ones2 else [true,false]

theorem pair_append (a b : List Bool) : pairs (a++b) = pairs a++pairs b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,pairs,ih,List.append_assoc]

theorem raised (b : Bool) (ps : List Bool) (W R : List Bool) :
    ∃ ts, Adv (false::W) (true::(second b++pairs ps++pair true++R)) (false::(Y++word ts++W)) R := by
  cases b with
  | false => exact (forward ps).2 W R
  | true =>
    obtain ⟨ts,h⟩ := (forward ps).1 (Y++W) R
    refine ⟨ts++[.y],?_⟩
    have g := trans (a4 W (pairs ps++pair true++R)) h
    simpa only [word_append,word,token,List.append_nil,List.append_assoc,second,ite_true,List.cons_append,List.nil_append] using g

-- A backward turn raises the first member of a pair. The last two
-- pairs are both (1,2), so the paired carry must encounter a 2 before
-- exhausting its supply. The matched token records the resulting sweep.
theorem paired (ps : List Bool) (k : Nat) (ts : List Tok) (L R : List Bool) :
    ∃ us, Adv (false::(rep Y k++T++word ts++L)) (true::(pairs ps++pair true++pair true++R))
      (false::(Y++word us++L)) R := by
  induction ps generalizing k with
  | nil =>
    refine ⟨.z k::ts,?_⟩
    have g := trans (a9 (rep Y k++T++word ts++L) ([true,true,false]++R))
      (a4 (ZB++rep Y k++T++word ts++L) R)
    simpa only [pairs,List.nil_append,word,token,List.append_assoc,pair,ite_true,List.cons_append] using g
  | cons b ps ih =>
    cases b with
    | false =>
      obtain ⟨us,h⟩ := ih (k+1)
      refine ⟨us,?_⟩
      have g := a6 (rep Y k++T++word ts++L) (pairs ps++pair true++pair true++R)
      have h' : Adv (false::(Y++(rep Y k++T++word ts++L))) (true::(pairs ps++pair true++pair true++R)) (false::(Y++word us++L)) R := by
        simpa only [rep,List.append_assoc] using h
      simpa only [pairs,pair,Bool.false_eq_true,ite_false,ite_true,List.append_assoc,List.cons_append,List.nil_append] using trans g h'
    | true =>
      cases ps with
      | nil =>
        let W := rep Y k++T++word ts++L
        obtain ⟨us,h⟩ := raised true [] (ZB++W) R
        refine ⟨us++(.z k::ts),?_⟩
        have g := trans (a9 W (ones2++pair true++R)) h
        simpa only [W,pairs,pair,word_append,word,token,List.append_assoc,List.cons_append,List.nil_append,ite_true] using g
      | cons c cs =>
        let W := rep Y k++T++word ts++L
        obtain ⟨us,h⟩ := raised c (cs++[true]) (ZB++W) R
        refine ⟨us++(.z k::ts),?_⟩
        have h' : Adv (false::(ZB++W)) (true::(second c++pairs cs++pair true++pair true++R)) (false::(Y++word us++(ZB++W))) R := by
          simpa only [pair_append,pairs,List.append_assoc,List.append_nil] using h
        have g := trans (a9 W (second c++pairs cs++pair true++pair true++R)) h'
        cases c <;> simpa only [W,pairs,pair,second,word_append,word,token,List.append_assoc,List.cons_append,List.nil_append,ite_true,Bool.false_eq_true,ite_false] using g

theorem pairs_false (k : Nat) : pairs (List.replicate k false) = rep (pair false) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,pairs,rep,ih]

theorem popMatched (k : Nat) (L R : List Bool) :
    Adv (M++token (.z k)++L) R (M++L) (pairs (List.replicate k false++[true,false])++R) := by
  let W := rep Y k++T++L
  have h := trans (b4 ([true,false,false,true,false,true]++W) R) (b5 (N++W) (pair false++R))
  have h' : Adv (M++token (.z k)++L) R (N++W) (pair true++pair false++R) := by
    simpa only [W,token,List.append_assoc,List.cons_append,List.nil_append] using h
  have hstep : ∀ U V : List Bool, run0 p 4 ⟨0,N++Y++U,V⟩ = some ⟨0,N++U,pair false++V⟩ := by intro U V; rfl
  have hs := sweepL p 0 N [] Y (pair false) 4 hstep k (T++L) (pair true++pair false++R)
  obtain ⟨n,hn,he⟩ := h'
  refine ⟨n+4*k,by omega,?_⟩
  have hh : run0 p (4*k) ⟨0,N++W,pair true++pair false++R⟩ = some ⟨0,M++L,pairs (List.replicate k false++[true,false])++R⟩ := by
    simpa only [W,pair_append,pairs_false,pairs,List.append_assoc,List.nil_append,List.cons_append] using hs
  exact join0 he hh

-- Sweep backward through the left grammar. All pairs prepended on the
-- right precede two fixed terminal (1,2) pairs. A token x turns the sweep;
-- a token z traverses its matched block and restores the sweep marker.
theorem backward (ts : List Tok) (ps : List Bool) (n : Nat) (R : List Bool) :
    ∃ us k, n ≤ k ∧ Adv (M++word ts++List.replicate (n+2) false) (pairs ps++pair true++pair true++R)
      (false::(Y++word us++List.replicate k false)) R := by
  induction ts generalizing ps with
  | nil =>
    obtain ⟨us,h⟩ := (forward (false::(ps++[true]))).1 (List.replicate n false) R
    refine ⟨us,n,by omega,?_⟩
    have h' : Adv (false::List.replicate n false) (pair false++pairs ps++pair true++pair true++R) (false::(Y++word us++List.replicate n false)) R := by
      simpa only [pairs,pair_append,List.append_assoc,List.append_nil] using h
    have g := trans (b4 (false::List.replicate n false) (pairs ps++pair true++pair true++R)) h'
    simpa only [word,List.nil_append,List.replicate_succ,List.append_assoc,List.cons_append] using g
  | cons t ts ih =>
    cases t with
    | y =>
      obtain ⟨us,k,hk,h⟩ := ih (false::ps)
      refine ⟨us,k,hk,?_⟩
      have h' : Adv (M++word ts++List.replicate (n+2) false) (pair false++(pairs ps++pair true++pair true++R)) (false::(Y++word us++List.replicate k false)) R := by
        simpa only [pairs,List.append_assoc] using h
      have g := trans (b4 (M++word ts++List.replicate (n+2) false) (pairs ps++pair true++pair true++R)) h'
      simpa only [word,token,List.append_assoc,List.cons_append,List.nil_append] using g
    | x =>
      obtain ⟨us,h⟩ := paired ps 0 ts (List.replicate (n+2) false) R
      refine ⟨us,n+2,by omega,?_⟩
      have h' : Adv (false::(T++word ts++List.replicate (n+2) false)) (true::(pairs ps++pair true++pair true++R)) (false::(Y++word us++List.replicate (n+2) false)) R := by
        simpa only [rep,List.nil_append] using h
      have g := trans (b7 (word ts++List.replicate (n+2) false) (pairs ps++pair true++pair true++R)) h'
      simpa only [word,token,List.append_assoc,List.cons_append,List.nil_append] using g
    | z a =>
      obtain ⟨us,k,hk,h⟩ := ih (List.replicate a false++[true,false]++ps)
      refine ⟨us,k,hk,?_⟩
      have h' : Adv (M++word ts++List.replicate (n+2) false) (pairs (List.replicate a false++[true,false])++(pairs ps++pair true++pair true++R)) (false::(Y++word us++List.replicate k false)) R := by
        simpa only [pair_append,List.append_assoc] using h
      have g := trans (popMatched a (word ts++List.replicate (n+2) false) (pairs ps++pair true++pair true++R)) h'
      simpa only [word,List.append_assoc] using g

def Frontier (ts : List Tok) (l r : Nat) : Z0 :=
  ⟨0,false::(Y++word ts++List.replicate l false),List.replicate r false⟩

theorem cycle (ts : List Tok) (n m : Nat) :
    ∃ us k t, n ≤ k ∧ 0<t ∧ run0 p t (Frontier ts (n+2) (m+8)) = some (Frontier us k m) := by
  let W := word ts++List.replicate (n+2) false
  let R := List.replicate m false
  have h := trans (a17 (Y++W) (false::R)) (b5 (M++W) (pair true++R))
  obtain ⟨us,k,hk,g⟩ := backward ts [] n R
  have g' : Adv (M++W) (pair true++pair true++R) (false::(Y++word us++List.replicate k false)) R := by
    simpa only [W,pairs,List.nil_append,List.append_assoc] using g
  obtain ⟨t,ht,he⟩ := trans h g'
  exact ⟨us,k,t,hk,ht,by simpa only [Frontier,W,R,List.append_assoc,List.replicate_succ,List.cons_append,List.nil_append,List.replicate_zero] using he⟩

theorem seed (n m : Nat) :
    ∃ ts t, run0 p t ⟨0,List.replicate (n+3) false,List.replicate (m+8) false⟩ = some (Frontier ts n m) := by
  let W := List.replicate n false
  let R := List.replicate m false
  have h := trans (a17 (false::false::W) (false::R)) (b5 (false::W) (pair true++R))
  obtain ⟨ts,g⟩ := (forward [true]).1 W R
  have g' : Adv (false::W) (pair true++pair true++R) (false::(Y++word ts++W)) R := by
    simpa only [pairs,List.nil_append,List.append_assoc] using g
  obtain ⟨t,ht,he⟩ := trans h g'
  exact ⟨ts,t,by simpa only [Frontier,W,R,List.append_assoc,List.replicate_succ,List.cons_append,List.nil_append,List.replicate_zero] using he⟩

theorem grow (n : Nat) (ts : List Tok) (l r : Nat) (hl : 2*n ≤ l) (hr : 8*n ≤ r) :
    ∃ t us k m, n≤t ∧ run0 p t (Frontier ts l r) = some (Frontier us k m) := by
  induction n generalizing ts l r with
  | zero => exact ⟨0,ts,l,r,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨us,k,t,hk,ht,he⟩ := cycle ts (l-2) (r-8)
    rw [show l-2+2=l by omega,show r-8+8=r by omega] at he
    obtain ⟨u,vs,k',m',hu,he'⟩ := ih us k (r-8) (by omega) (by omega)
    exact ⟨t+u,vs,k',m',by omega,join0 he he'⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨ts,t,hs⟩ := seed (2*n) (8*n)
  obtain ⟨u,us,k,r,hu,hg⟩ := grow n ts (2*n) (8*n) (by omega) (by omega)
  let z : Z := ⟨0,0,List.replicate (2*n+3) false,List.replicate (8*n+8) false⟩
  have he := join0 hs hg
  have hz := (run_project p (t+u) z).trans he
  cases h : zrun p (t+u) z with
  | none => simp [h] at hz
  | some w =>
    have hrun := zrun_sound p m hm (t+u) z w h
    have hb : embed z = blank := BB6.Agent43.PaddedMacroCounter.padded_blank _ _ (by simp) (by simp)
    rw [hb,show t+u=n+(t+u-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (t+u-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.Grammar
