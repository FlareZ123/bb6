import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD74
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => none
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def O (n : Nat) := rep [true] n
def P (n : Nat) (L : List Bool) := false::true::false::true::(O n ++ L)
def Q (n : Nat) (L : List Bool) := false::true::false::true::true::false::true::(O n ++ L)
def ap0 (n : Nat) (L R : List Bool) : Z0 := ⟨0,false::P n L,R⟩
def ap1 (n : Nat) (L R : List Bool) : Z0 := ⟨0,true::P n L,R⟩
def aq1 (n : Nat) (L R : List Bool) : Z0 := ⟨0,true::Q n L,R⟩
def encL : List Nat → List Bool
  | [] => []
  | a::xs => P (a+1) (encL xs)

inductive Tok where
  | normal (b : Nat)
  | bridge (c : Nat)
def enc : List Tok → List Bool
  | [] => []
  | .normal b :: xs => false::true::false::true::true::(O b ++ enc xs)
  | .bridge c :: xs => false::true::false::true::false::true::(O c ++ enc xs)

def Inv (n : Nat) (xs : List Nat) (k : Nat) (ts : List Tok) : Z0 :=
  ap0 n (encL xs) (O (k+1) ++ enc ts)

def Live (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t a = some b
theorem compose {a b c} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨s,hs,g⟩ := g
  exact ⟨t+s,by omega,join0 h g⟩

theorem appendO (m n : Nat) : O m ++ O n = O (m+n) := by
  induction m with
  | zero => simp [O,rep]
  | succ m ih =>
    rw [Nat.succ_add]
    change true::(O m ++ O n) = true::O (m+n)
    rw [ih]

theorem consume (n k : Nat) (L R : List Bool) :
    Live (ap0 n L (O (k+1) ++ R)) (ap0 (n+k+1) L R) := by
  have h := sweepR table 0 [false,false,true,false,true] [] [true] [true] 15
    (by intro L R; rfl) (k+1) (O n ++ L) R
  change run0 table (15*(k+1)) (ap0 n L (O (k+1) ++ R)) =
    some ⟨0,false::false::true::false::true::(O (k+1) ++ (O n ++ L)),R⟩ at h
  rw [← List.append_assoc,appendO,show k+1+n=n+k+1 by omega] at h
  exact ⟨15*(k+1),by omega,h⟩

theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table (5*n) ⟨2,true::(O n ++ L),false::false::R⟩ =
      some ⟨2,true::L,false::false::(O n ++ R)⟩ := by
  simpa only [O,List.cons_append,List.nil_append] using
    sweepL table 2 [true] [false,false] [true] [true] 5
      (by intro L R; rfl) n L R

theorem next (n a : Nat) (L T : List Bool) :
    Live (ap1 (n+1) (P a L) T) (aq1 a L (O n ++ false::true::T)) := by
  have h : run0 table 6 (ap1 (n+1) (P a L) T) =
      some ⟨2,true::(O (n+1) ++ P a L),[false,false,false,true] ++ T⟩ := by rfl
  have g := leftSweep (n+1) (P a L) (false::true::T)
  have e : run0 table 11 ⟨2,true::P a L,false::false::(O (n+1) ++ false::true::T)⟩ =
      some (aq1 a L (O n ++ false::true::T)) := by rfl
  exact ⟨6+5*(n+1)+11,by omega,join0 (join0 h g) e⟩

theorem pair (n a : Nat) (L T : List Bool) :
    Live (ap1 (n+1) (P a L) T)
      (ap1 (a+1) L (false::true::(O n ++ false::true::T))) := by
  have h := next n a L T
  have g : Live (aq1 a L (O n ++ false::true::T))
      (ap1 (a+1) L (false::true::(O n ++ false::true::T))) := ⟨22,by omega,rfl⟩
  exact compose h g

theorem boundary (n : Nat) (T : List Bool) :
    Live (ap1 (n+1) [] T) (ap0 0 [] (O (n+1) ++ false::true::T)) := by
  have h : run0 table 6 (ap1 (n+1) [] T) =
      some ⟨2,true::(O (n+1) ++ []),[false,false,false,true] ++ T⟩ := by rfl
  have g := leftSweep (n+1) [] (false::true::T)
  have e : run0 table 11 ⟨2,[true],false::false::(O (n+1) ++ false::true::T)⟩ =
      some (ap1 0 [] (O n ++ false::true::T)) := by rfl
  have f : run0 table 17 (ap1 0 [] (O n ++ false::true::T)) =
      some (ap0 0 [] (O (n+1) ++ false::true::T)) := by rfl
  exact ⟨6+5*(n+1)+11+17,by omega,join0 (join0 (join0 h g) e) f⟩

theorem sweep (xs : List Nat) (n : Nat) (T : List Bool) (ts : List Tok)
    (ht : false::true::T = enc ts) :
    ∃ k ts', Live (ap1 (n+2) (encL xs) T) (Inv 0 [] k ts') := by
  induction xs generalizing n T ts with
  | nil =>
    have h := boundary (n+1) T
    exact ⟨n+1,ts,by simpa only [Inv,encL,ht] using h⟩
  | cons a xs ih =>
    let U := false::true::(O (n+1) ++ false::true::T)
    have hU : false::true::U = enc (.normal n :: ts) := by
      change false::true::false::true::true::(O n ++ false::true::T) =
        false::true::false::true::true::(O n ++ enc ts)
      rw [ht]
    have h : Live (ap1 (n+2) (encL (a::xs)) T) (ap1 (a+2) (encL xs) U) :=
      pair (n+1) (a+1) (encL xs) T
    obtain ⟨k,ts',g⟩ := ih a U (.normal n::ts) hU
    exact ⟨k,ts',compose h g⟩

theorem blankExtend (n : Nat) (L : List Bool) :
    Live (ap0 n L []) (ap1 (n+1) L [false,true,true,true]) := ⟨53,by omega,rfl⟩

theorem delimiterNormal (n b : Nat) (L : List Bool) (ts : List Tok) :
    Live (ap0 n L (enc (.normal b::ts)))
      (ap1 1 (P n L) (O b ++ enc ts)) := ⟨5,by omega,rfl⟩

theorem delimiterBridge (n c : Nat) (L : List Bool) (ts : List Tok) :
    Live (ap0 n L (enc (.bridge c::ts)))
      (ap0 1 (P n L) (O (c+1) ++ enc ts)) := ⟨5,by omega,rfl⟩

theorem grow (n : Nat) (xs : List Nat) (k : Nat) (ts : List Tok) :
    ∃ n' xs' k' ts', Live (Inv n xs k ts) (Inv n' xs' k' ts') := by
  have h := consume n k (encL xs) (enc ts)
  cases ts with
  | nil =>
    have g := blankExtend (n+k+1) (encL xs)
    obtain ⟨j,us,e⟩ := sweep xs (n+k) [false,true,true,true] [.normal 1] rfl
    exact ⟨0,[],j,us,compose (compose h g) e⟩
  | cons tok ts =>
    cases tok with
    | normal b =>
      have g := delimiterNormal (n+k+1) b (encL xs) ts
      have e := pair 0 (n+k+1) (encL xs) (O b ++ enc ts)
      let U := false::true::false::true::(O b ++ enc ts)
      have hU : false::true::U = enc (.bridge b::ts) := rfl
      obtain ⟨j,us,f⟩ := sweep xs (n+k) U (.bridge b::ts) hU
      exact ⟨0,[],j,us,compose (compose (compose h g) e) f⟩
    | bridge c =>
      have g := delimiterBridge (n+k+1) c (encL xs) ts
      exact ⟨1,(n+k)::xs,c,ts,compose h g⟩

theorem seed : run0 table 78 ⟨0,[],[]⟩ = some (Inv 2 [] 0 []) := rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t n xs j ts, k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some (Inv n xs j ts) := by
    intro k
    induction k with
    | zero => exact ⟨78,2,[],0,[],by omega,seed⟩
    | succ k ih =>
      obtain ⟨t,n,xs,j,ts,ht,hr⟩ := ih
      obtain ⟨n',xs',j',ts',s,hs,h⟩ := grow n xs j ts
      exact ⟨t+s,n',xs',j',ts',by omega,join0 hr h⟩
  intro n
  obtain ⟨t,a,xs,j,ts,ht,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (Inv a xs j ts) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent32Raw30ZeroREOneRD74
