import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD79
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def a : List Bool := [false,true]
def b : List Bool := [false,true,true]
def AA (n : Nat) := rep a n
def OO (n : Nat) := rep [true,true] n
def pad (d : Bool) : List Bool := if d then [false] else []
def A (L R : List Bool) : Z0 := ⟨0,false::L,R⟩
def B (L T : List Bool) : Z0 := A L (true::true::T)
def E (L R : List Bool) : Z0 := ⟨4,R.headD false::L,R.tail⟩
def So (n : Nat) (L : List Bool) := false::true::(OO n++L)
def Se (n : Nat) (L : List Bool) := false::true::true::(OO n++L)
def Qo (n : Nat) (L : List Bool) := So n (false::true::true::L)
def Qe (n : Nat) (L : List Bool) := Se n (false::true::true::L)
def Pe (n : Nat) (L : List Bool) := false::Se n L
def Po (n : Nat) (L : List Bool) := false::false::true::true::true::(OO n++L)
def inc (L : List Bool) := false::false::true::L.drop 2
def inc3 (L : List Bool) := false::false::true::true::true::L.drop 2

inductive Stack : List Bool → Prop
  | nil : Stack []
  | even (n : Nat) (L : List Bool) : Stack L → Stack (Pe n L)
  | odd (n : Nat) (L : List Bool) : Stack L → Stack (Po n L)

inductive Pure : List Bool → Prop
  | last (n : Nat) (d : Bool) : Pure (AA n++pad d)
  | more (n : Nat) (W : List Bool) : Pure W → Pure (AA n++b++a++W)

inductive Right : List Bool → Prop
  | pure (W : List Bool) : Pure W → Right W
  | mark (n : Nat) (W : List Bool) : Pure W → Right (AA n++false::W)

def Live (u v : Z0) : Prop := ∃ k, 0 < k ∧ run0 table k u = some v

theorem compose {u v w : Z0} (h : Live u v) (g : Live v w) : Live u w := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨j,hj,g⟩ := g
  exact ⟨k+j,by omega,join0 h g⟩

theorem aaAppend (n m : Nat) : AA n++AA m = AA (n+m) := by
  induction n with
  | zero => simp [AA,rep]
  | succ n ih =>
    rw [Nat.succ_add]
    change (a++AA n)++AA m = a++AA (n+m)
    rw [List.append_assoc,ih]

theorem aaPush (n : Nat) (T : List Bool) : AA n++(a++T) = AA (n+1)++T := by
  rw [← List.append_assoc]
  have h : AA n++a = AA (n+1) := rep_snoc a n
  rw [h]

theorem ooShift (n : Nat) (T : List Bool) : OO n++true::T = true::(OO n++T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::(OO n++true::T) = true::true::true::(OO n++T)
    rw [ih]

theorem purePrefix (n : Nat) (W : List Bool) (h : Pure W) : Pure (AA n++W) := by
  cases h with
  | last m d =>
    rw [← List.append_assoc,aaAppend]
    exact Pure.last (n+m) d
  | more m V hV =>
    simpa only [List.append_assoc,aaAppend] using
      (show Pure ((AA n++AA m)++b++a++V) by
        rw [aaAppend]; exact Pure.more (n+m) V hV)

theorem pureHead (W : List Bool) (h : Pure W) : W.headD false = false := by
  cases h with
  | last n d => cases n <;> cases d <;> rfl
  | more n V hV => cases n <;> rfl

theorem pureRestore (W : List Bool) (h : Pure W) : Pure (false::W.tail) := by
  have hh := pureHead W h
  cases W with
  | nil => exact Pure.last 0 true
  | cons x W =>
    cases x with
    | false => exact h
    | true => contradiction

theorem stackInc3 (L : List Bool) (h : Stack L) : Stack (inc3 L) := by
  cases h with
  | nil => exact Stack.odd 0 [] Stack.nil
  | even n V hV => exact Stack.odd (n+1) V hV
  | odd n V hV => exact Stack.even (n+2) V hV

theorem incTwo (L T : List Bool) :
    run0 table 14 (B (inc L) T) = some (A (inc3 L) T) := rfl

theorem leftS2 (L T : List Bool) (h : Stack L) :
    run0 table 10 (A (Se 0 L) (true::T)) = some (B (inc L) (false::T)) := by
  cases h <;> rfl

theorem leftQ2 (L T : List Bool) (h : Stack L) :
    run0 table 13 (A (Qe 0 L) (true::T)) = some (B (inc L) (b++false::T)) := by
  cases h <;> rfl

theorem evenReturn (n : Nat) (L T : List Bool) (hL : Stack L) :
    Live (A (Se n L) (true::T)) (A (inc3 L) (AA n++false::T)) := by
  induction n generalizing T with
  | zero =>
    exact ⟨24,by omega,join0 (leftS2 L T hL) (incTwo L (false::T))⟩
  | succ n ih =>
    have h : Live (A (Se (n+1) L) (true::T))
        (A (Se n L) (true::true::false::T)) := ⟨8,by omega,rfl⟩
    have g := ih (true::false::T)
    change Live (A (Se n L) (true::true::false::T))
      (A (inc3 L) (AA n++(a++false::T))) at g
    rw [aaPush] at g
    exact compose h g

theorem qEvenReturn (n : Nat) (L T : List Bool) (hL : Stack L) :
    Live (A (Qe n L) (true::T)) (A (inc3 L) (b++AA n++false::T)) := by
  induction n generalizing T with
  | zero =>
    exact ⟨27,by omega,join0 (leftQ2 L T hL) (incTwo L (b++false::T))⟩
  | succ n ih =>
    have h : Live (A (Qe (n+1) L) (true::T))
        (A (Qe n L) (true::true::false::T)) := ⟨8,by omega,rfl⟩
    have g := ih (true::false::T)
    change Live (A (Qe n L) (true::true::false::T))
      (A (inc3 L) (b++AA n++(a++false::T))) at g
    rw [List.append_assoc b (AA n),aaPush,← List.append_assoc] at g
    exact compose h g

theorem qOddReturn (n : Nat) (L T : List Bool) (hL : Stack L) :
    Live (A (Qo n L) (true::T)) (A (inc3 L) (AA (n+1)++false::T)) := by
  induction n generalizing T with
  | zero =>
    have h : Live (A (Qo 0 L) (true::T)) (A (Se 0 L) (true::true::false::T)) :=
      ⟨8,by omega,rfl⟩
    exact compose h (evenReturn 0 L (true::false::T) hL)
  | succ n ih =>
    have h : Live (A (Qo (n+1) L) (true::T))
        (A (Qo n L) (true::true::false::T)) := ⟨8,by omega,rfl⟩
    have g := ih (true::false::T)
    change Live (A (Qo n L) (true::true::false::T))
      (A (inc3 L) (AA (n+1)++(a++false::T))) at g
    rw [aaPush] at g
    exact compose h g

theorem oddPump (n : Nat) (L T : List Bool) :
    run0 table (8*n) (B (So n L) T) = some (B (So 0 L) (AA n++T)) := by
  simpa only [B,A,So,OO,AA,rep,List.append_assoc,List.nil_append,List.cons_append] using
    sweepL table 0 [false,false,true] [true,true] [true,true] a 8
      (by intro L R; rfl) n L T

theorem blankPop (L : List Bool) (hL : Stack L) (T : List Bool) (hT : Pure T) :
    ∃ L' W, Stack L' ∧ Pure W ∧ Live (B (So 0 L) T) (A L' W) := by
  induction hL generalizing T with
  | nil =>
    have h : run0 table 10 (B (So 0 []) T) = some (B (inc []) (a++T)) := rfl
    refine ⟨inc3 [],a++T,stackInc3 [] Stack.nil,?_,⟨24,by omega,join0 h (incTwo [] (a++T))⟩⟩
    simpa only [AA,rep,List.append_nil] using purePrefix 1 T hT
  | even n L hL ih =>
    cases n with
    | zero =>
      have h : run0 table 13 (B (So 0 (Pe 0 L)) T) =
          some (B (inc L) (b++a++T)) := by cases hL <;> rfl
      refine ⟨inc3 L,b++a++T,stackInc3 L hL,?_,⟨27,by omega,join0 h (incTwo L (b++a++T))⟩⟩
      exact Pure.more 0 T hT
    | succ n =>
      have h : Live (B (So 0 (Pe (n+1) L)) T) (B (Se n L) (b++a++T)) :=
        ⟨11,by omega,rfl⟩
      have g := evenReturn n L (true::(b++a++T)) hL
      change Live (B (Se n L) (b++a++T)) (A (inc3 L) (AA n++(a++(b++a++T)))) at g
      rw [aaPush] at g
      refine ⟨inc3 L,AA (n+1)++(b++a++T),stackInc3 L hL,?_,compose h g⟩
      simpa only [List.append_assoc] using Pure.more (n+1) T hT
  | odd n L hL ih =>
    have h : run0 table 11 (B (So 0 (Po n L)) T) =
        some (B (So n L) (b++a++T)) := rfl
    have g := oddPump n L (b++a++T)
    have hT' : Pure (AA n++(b++a++T)) := by
      simpa only [List.append_assoc] using Pure.more n T hT
    obtain ⟨L',W,hL',hW,k⟩ := ih (AA n++(b++a++T)) hT'
    exact ⟨L',W,hL',hW,compose ⟨11+8*n,by omega,join0 h g⟩ k⟩

theorem blankGrow (L R : List Bool) (hL : Stack L)
    (hR : R=[] ∨ R=[false] ∨ R=[false,false]) :
    ∃ L' W, Stack L' ∧ Pure W ∧ Live (A L R) (A L' W) := by
  have h : run0 table 20 (A L R) = some (B (So 0 L) [false]) := by
    rcases hR with h|h|h <;> rw [h] <;> rfl
  obtain ⟨L',W,hL',hW,g⟩ := blankPop L hL [false] (Pure.last 0 true)
  exact ⟨L',W,hL',hW,compose ⟨20,by omega,h⟩ g⟩

theorem enter2 (L T : List Bool) :
    run0 table 3 (A L (a++T)) = some (E (false::true::true::L) T) := rfl

theorem enter3 (L T : List Bool) :
    run0 table 4 (A L (false::(a++T))) = some (E (true::false::true::true::L) T) := rfl

theorem eSweep (n : Nat) (L T : List Bool) :
    run0 table (2*n) (E L (AA n++T)) = some (E (OO n++L) T) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 2 (E L (a++(AA n++T))) =
        some (E (true::true::L) (AA n++T)) := rfl
    have H := join0 h (ih (true::true::L))
    rw [Nat.mul_succ,Nat.add_comm (2*n) 2]
    have ho : OO n++[true,true] = OO (n+1) := rep_snoc [true,true] n
    change run0 table (2+2*n) (E L (a++(AA n++T))) =
      some (E (OO n++([true,true]++L)) T) at H
    rw [← List.append_assoc (OO n) [true,true] L,ho] at H
    simpa only [AA,rep,List.append_assoc] using H

theorem rightExit2 (n : Nat) (L V : List Bool) :
    run0 table (3+2*n+1) (A L (AA n++b++a++V)) =
      some (A (false::(OO n++false::true::true::L)) (true::V)) := by
  have h := enter2 L (AA n++true::(a++V))
  have g := eSweep n (false::true::true::L) (true::(a++V))
  have k : run0 table 1 (E (OO n++false::true::true::L) (true::(a++V))) =
      some (A (false::(OO n++false::true::true::L)) (true::V)) := rfl
  have H := join0 (join0 h g) k
  have hw : a++(AA n++true::(a++V)) = AA n++b++a++V := by
    have hh := aaPush n (true::(a++V))
    change AA n++(a++true::(a++V)) = a++(AA n++true::(a++V)) at hh
    simpa only [b,a,List.append_assoc,List.cons_append,List.nil_append] using hh.symm
  rw [hw] at H
  exact H

theorem rightExit3 (n : Nat) (L V : List Bool) :
    run0 table (4+2*n+1) (A L (false::(AA n++b++a++V))) =
      some (A (Qo n L) (true::V)) := by
  have h := enter3 L (AA n++true::(a++V))
  have g := eSweep n (true::false::true::true::L) (true::(a++V))
  have k : run0 table 1 (E (OO n++true::false::true::true::L) (true::(a++V))) =
      some (A (false::(OO n++true::false::true::true::L)) (true::V)) := rfl
  have H := join0 (join0 h g) k
  have hw : a++(AA n++true::(a++V)) = AA n++b++a++V := by
    have hh := aaPush n (true::(a++V))
    change AA n++(a++true::(a++V)) = a++(AA n++true::(a++V)) at hh
    simpa only [b,a,List.append_assoc,List.cons_append,List.nil_append] using hh.symm
  rw [hw,ooShift] at H
  exact H

def endL2 (n : Nat) (L : List Bool) :=
  match n with
  | 0 => Se 0 L
  | n+1 => Qo n L

theorem eFinish2 (n : Nat) (L R : List Bool)
    (h0 : R.headD false = false) (h1 : R.tail.headD false = false) :
    run0 table 6 (E (OO n++false::true::true::L) R) =
      some (A (endL2 n L) (true::R.drop 2)) := by
  cases R with
  | nil => cases n <;> rfl
  | cons x R =>
    cases x with
    | true => contradiction
    | false =>
      cases R with
      | nil => cases n <;> rfl
      | cons y R =>
        cases y with
        | true => contradiction
        | false => cases n <;> rfl

theorem end2 (n : Nat) (L R : List Bool) (hL : Stack L)
    (h0 : R.headD false = false) (h1 : R.tail.headD false = false) :
    Live (A L (AA (n+1)++R)) (A (inc3 L) (AA n++false::R.drop 2)) := by
  have h := enter2 L (AA n++R)
  have g := eSweep n (false::true::true::L) R
  have k := eFinish2 n L R h0 h1
  have H : Live (A L (AA (n+1)++R)) (A (endL2 n L) (true::R.drop 2)) := by
    refine ⟨3+2*n+6,by omega,?_⟩
    simpa only [AA,rep,List.append_assoc] using join0 (join0 h g) k
  cases n with
  | zero => exact compose H (evenReturn 0 L (R.drop 2) hL)
  | succ n => exact compose H (qOddReturn n L (R.drop 2) hL)

theorem end3zero (L : List Bool) (hL : Stack L) (d : Bool) :
    Live (A L (false::(AA 1++pad d))) (A (inc3 L) a) := by
  have h := enter3 L (pad d)
  have g : run0 table 11 (E (true::false::true::true::L) (pad d)) =
      some (B (inc L) a) := by cases d <;> cases hL <;> rfl
  exact ⟨29,by omega,join0 (join0 h g) (incTwo L a)⟩

theorem end3succ (n : Nat) (L : List Bool) (hL : Stack L) (d : Bool) :
    Live (A L (false::(AA (n+2)++pad d))) (A (inc3 L) (b++AA n++[false])) := by
  have h := enter3 L (AA (n+1)++pad d)
  have g := eSweep (n+1) (true::false::true::true::L) (pad d)
  have k : run0 table 6 (E (OO (n+1)++true::false::true::true::L) (pad d)) =
      some (A (Qe n L) [true]) := by
    have H : run0 table 6 (E (OO (n+1)++true::false::true::true::L) (pad d)) =
        some (A (false::true::(OO n++true::false::true::true::L)) [true]) := by
      cases d <;> rfl
    rw [ooShift] at H
    exact H
  have H : Live (A L (false::(AA (n+2)++pad d))) (A (Qe n L) [true]) := by
    refine ⟨4+2*(n+1)+6,by omega,?_⟩
    simpa only [AA,rep,List.append_assoc] using join0 (join0 h g) k
  exact compose H (qEvenReturn n L [] hL)

#print axioms blankGrow
#print axioms end2
#print axioms rightExit3
#print axioms end3succ
end BB6.Agent32Raw30ZeroREOneRD79
