import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7D122OddRecords
open BB6Coverage BB6Coverage.Agent31Pump
open Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

/-- Exact residual 1RB0LE_1RC1RF_0RD---_0LD1RE_1LA0LF_0RB0RE. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

inductive Tail where
  | last
  | more (j m : Nat) (rest : Tail)

def enc : Tail → List Bool
  | .last => w "01011"
  | .more j m rest => rep (w "01") (2*j+3) ++ rep [true] (m+1) ++ enc rest

def cut : Tail → List Bool
  | .last => w "011"
  | .more j m rest => rep (w "01") (2*j+2) ++ rep [true] (m+1) ++ enc rest

theorem enc_cut (s : Tail) : enc s=(w "01")++cut s := by cases s <;> rfl

inductive Stack where
  | base (k : Nat)
  | more (j : Nat) (rest : Stack)

def encS : Stack → List Bool
  | .base k => [true]++rep (w "0101") k++[false]
  | .more j rest => [true]++rep (w "01") (2*j+3)++encS rest

def body : Stack → List Bool
  | .base k => rep (w "0101") k++[false]
  | .more j rest => rep (w "01") (2*j+3)++encS rest

theorem stack_head (s : Stack) : encS s=true::body s := by cases s <;> rfl

def D (k n : Nat) (s : Tail) : Z0 := ⟨3,(w "0010")++rep (w "1010") k++rep [true] (n+2)++enc s,[]⟩
def B (s : Tail) (R : List Bool) : Z0 := ⟨1,true::enc s,R⟩
def E (s : Tail) (R : Stack) : Z0 := ⟨4,(w "010101")++cut s,encS R⟩
def Live (a b : Z0) : Prop := ∃ t, 0<t ∧ run0 table t a=some b
def Returns (a : Z0) : Prop := ∃ k n s, Live a (D k n s)

theorem live_run {a b : Z0} {t : Nat} (ht : 0<t) (h : run0 table t a=some b) : Live a b := ⟨t,ht,h⟩
theorem live_join {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩
theorem live_then {a b c : Z0} {u : Nat} (h : Live a b) (g : run0 table u b=some c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t+u,by omega,join0 h g⟩
theorem ret_then {a b : Z0} (h : Live a b) (g : Returns b) : Returns a := by
  obtain ⟨k,n,s,g⟩ := g
  exact ⟨k,n,s,live_join h g⟩

-- The five primitive parameterized sweeps.
theorem e_alt (L R : List Bool) : run0 table 4 ⟨4,(w "010")++(w "1010")++L,R⟩=some ⟨4,(w "010")++L,(w "0101")++R⟩ := rfl
theorem b_alt (L R : List Bool) : run0 table 4 ⟨1,[true]++L,(w "0101")++(w "0101")++R⟩=some ⟨1,[true]++(w "0101")++L,(w "0101")++R⟩ := rfl
theorem b_unary (L R : List Bool) : run0 table 8 ⟨1,[true]++L,[true]++(w "0101")++R⟩=some ⟨1,[true]++(w "1111")++L,[true]++R⟩ := rfl
theorem b_record (L R : List Bool) : run0 table 4 ⟨1,[true]++L,[true]++(w "01")++R⟩=some ⟨1,[true]++(w "11")++L,[true]++R⟩ := rfl
theorem e_record (L R : List Bool) : run0 table 2 ⟨4,(w "010101")++(w "01")++L,R⟩=some ⟨4,(w "010101")++L,(w "01")++R⟩ := rfl
theorem b_restore (L R : List Bool) : run0 table 2 ⟨1,[true]++L,(w "010101")++(w "01")++R⟩=some ⟨1,[true]++(w "01")++L,(w "010101")++R⟩ := rfl

-- Repetition identities needed by the macro bridges.
theorem rep_add (a : List Bool) (m n : Nat) : rep a (m+n)=rep a m++rep a n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [show m+1+n=(m+n)+1 by omega]; simp only [rep,ih,List.append_assoc]
theorem rep_pair (a : List Bool) (n : Nat) : rep (a++a) n=rep a (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1)=2+2*n by omega]; calc
      _ = (a++a)++rep a (2*n) := by simp only [rep,ih]
      _ = rep a (2+2*n) := by rw [rep_add]; simp [rep]

theorem rep1_2 (n : Nat) : rep (w "11") n=rep [true] (2*n) := rep_pair [true] n
theorem rep1_4 (n : Nat) : rep (w "1111") n=rep [true] (4*n) := by
  rw [show (w "1111")=(w "11")++(w "11") by rfl,rep_pair,rep1_2]
  congr 1; omega

theorem base_return (k : Nat) (s : Tail) : Returns (B s (encS (.base k))) := by
  have h := sweepR table 1 [true] [true] (w "0101") (w "1111") 8 b_unary k (enc s) [false]
  have g : run0 table 8 ⟨1,true::(rep (w "1111") k++enc s),(w "10")⟩=some ⟨3,(w "0010111")++rep (w "1111") k++enc s,[]⟩ := rfl
  have H := join0 h g
  have eq : (w "0010111")++rep (w "1111") k++enc s=(w "0010")++rep (w "1010") 0++rep [true] (4*k+1+2)++enc s := by
    rw [rep1_4,show 4*k+1+2=3+4*k by omega,rep_add]; simp [rep,List.append_assoc]
  rw [eq] at H
  exact ⟨0,4*k+1,s,live_run (by omega) H⟩

theorem take_record (a : Nat) (s : Tail) (R : Stack) :
    Live (B s ([true]++rep (w "01") (a+1)++encS R))
      ⟨1,(w "00111")++rep (w "11") a++enc s,body R⟩ := by
  have h := sweepR table 1 [true] [true] (w "01") (w "11") 4 b_record (a+1) (enc s) (encS R)
  have g : run0 table 4 ⟨1,[true]++rep (w "11") (a+1)++enc s,[true]++encS R⟩=
      some ⟨1,(w "00111")++rep (w "11") a++enc s,body R⟩ := by
    rw [stack_head R]; rfl
  exact live_run (by omega) (join0 h g)

theorem record_finish (a : Nat) (s : Tail) :
    Live ⟨1,(w "00111")++rep (w "11") a++enc s,[false]⟩ (D 0 (2*a+1) s) := by
  have h : run0 table 2 ⟨1,(w "00111")++rep (w "11") a++enc s,[false]⟩=
      some ⟨3,(w "0010111")++rep (w "11") a++enc s,[]⟩ := rfl
  have eq : (w "0010111")++rep (w "11") a++enc s=(w "0010")++rep (w "1010") 0++rep [true] (2*a+1+2)++enc s := by
    rw [rep1_2,show 2*a+1+2=3+2*a by omega,rep_add]; simp [rep,List.append_assoc]
  rw [eq] at h
  exact live_run (by omega) h

theorem record_continue (a : Nat) (s : Tail) (R : List Bool) :
    Live ⟨1,(w "00111")++rep (w "11") a++enc s,(w "0101")++R⟩
      (B (.more 0 (2*a) s) (true::R)) := by
  have h : run0 table 19 ⟨1,(w "00111")++rep (w "11") a++enc s,(w "0101")++R⟩=
      some ⟨1,(w "10101011")++rep (w "11") a++enc s,true::R⟩ := rfl
  have eq : (w "10101011")++rep (w "11") a++enc s=true::enc (.more 0 (2*a) s) := by
    rw [rep1_2]; simp only [enc,rep,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq] at h
  exact live_run (by omega) h

theorem unwind (R : Stack) (a : Nat) (s : Tail) : Returns (B s ([true]++rep (w "01") (a+1)++encS R)) := by
  induction R generalizing a s with
  | base k =>
    have h := take_record a s (.base k)
    cases k with
    | zero => exact ⟨0,2*a+1,s,live_join h (record_finish a s)⟩
    | succ k =>
      have g := record_continue a s (rep (w "0101") k++[false])
      exact ret_then (live_join h g) (base_return k (.more 0 (2*a) s))
  | more j R ih =>
    have h := take_record a s (.more j R)
    have g := record_continue a s (rep (w "01") (2*j+1)++encS R)
    exact ret_then (live_join h g) (ih (2*j) (.more 0 (2*a) s))

theorem unwind_all (s : Tail) (R : Stack) : Returns (B s (encS R)) := by
  cases R with
  | base k => exact base_return k s
  | more j R => exact unwind R (2*j+2) s

theorem scan (s : Tail) (R : Stack) : Returns (E s R) := by
  induction s generalizing R with
  | last =>
    have h : run0 table 23 (E .last R)=some (B .last ((w "10101")++encS R)) := rfl
    exact ret_then (live_run (by omega) h) (unwind R 1 .last)
  | more j m s ih =>
    have h := sweepL table 4 (w "010101") [] (w "01") (w "01") 2 e_record (2*j+2) (rep [true] (m+1)++enc s) (encS R)
    have H : run0 table (2*(2*j+2)) (E (.more j m s) R)=
      some ⟨4,(w "010101")++rep [true] (m+1)++enc s,rep (w "01") (2*j+2)++encS R⟩ := by
      simpa only [E,cut,List.append_assoc,List.nil_append] using h
    cases m with
    | zero =>
      have g : run0 table 11 ⟨4,(w "010101")++rep [true] 1++enc s,rep (w "01") (2*j+2)++encS R⟩=
        some (E s (.more j R)) := by
        rw [enc_cut s]; rfl
      exact ret_then (live_run (by omega) (join0 H g)) (ih (.more j R))
    | succ m =>
      have g : run0 table 10 ⟨4,(w "010101")++rep [true] (m+1+1)++enc s,rep (w "01") (2*j+2)++encS R⟩=
        some ⟨1,(w "11")++rep [true] m++enc s,(w "010101")++rep (w "01") (2*j+2)++encS R⟩ := rfl
      have p := sweepR table 1 [true] (w "010101") (w "01") (w "01") 2 b_restore (2*j+2) (true::(rep [true] m++enc s)) (encS R)
      have P : run0 table (2*(2*j+2)) ⟨1,(w "11")++rep [true] m++enc s,(w "010101")++rep (w "01") (2*j+2)++encS R⟩=
        some ⟨1,true::(rep (w "01") (2*j+2)++true::(rep [true] m++enc s)),(w "010101")++encS R⟩ := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using p
      have q : run0 table 6 ⟨1,true::(rep (w "01") (2*j+2)++true::(rep [true] m++enc s)),(w "010101")++encS R⟩=
        some (B (.more (j+1) m s) (encS R)) := by
        have eq : 2*(j+1)+3=3+(2*j+2) := by omega
        change some ⟨1,(w "1010101")++rep (w "01") (2*j+2)++true::(rep [true] m++enc s),encS R⟩=some (B (.more (j+1) m s) (encS R))
        change some (⟨1,(w "1010101")++rep (w "01") (2*j+2)++true::(rep [true] m++enc s),encS R⟩ : Z0)=some (⟨1,true::(rep (w "01") (2*(j+1)+3)++rep [true] (m+1)++enc s),encS R⟩ : Z0)
        rw [eq,rep_add (w "01") 3 (2*j+2)]
        simp only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil]
      exact ret_then (live_run (by omega) (join0 (join0 (join0 H g) P) q)) (unwind_all (.more (j+1) m s) R)

theorem d_in (k n : Nat) (s : Tail) :
    Live (D k n s) ⟨4,(w "010")++rep [true] (n+2)++enc s,rep (w "0101") k++[false]⟩ := by
  have h : run0 table 3 (D k n s)=some ⟨4,(w "010")++rep (w "1010") k++rep [true] (n+2)++enc s,[false]⟩ := rfl
  have g := sweepL table 4 (w "010") [] (w "1010") (w "0101") 4 e_alt k (rep [true] (n+2)++enc s) [false]
  exact live_then (live_run (by omega) h) (by simpa only [List.append_assoc,List.nil_append] using g)

theorem closed (k n : Nat) (s : Tail) : Returns (D k n s) := by
  have h := d_in k n s
  cases n with
  | zero =>
    have g : run0 table 9 ⟨4,(w "010")++rep [true] 2++enc s,rep (w "0101") k++[false]⟩=some (E s (.base k)) := by
      rw [enc_cut s]; rfl
    exact ret_then (live_then h g) (scan s (.base k))
  | succ n =>
    have g : run0 table 8 ⟨4,(w "010")++rep [true] (n+1+2)++enc s,rep (w "0101") k++[false]⟩=
      some ⟨1,(w "11")++rep [true] n++enc s,(w "0101")++rep (w "0101") k++[false]⟩ := rfl
    have p := sweepR table 1 [true] (w "0101") (w "0101") (w "0101") 4 b_alt k (true::(rep [true] n++enc s)) [false]
    have P : run0 table (4*k) ⟨1,(w "11")++rep [true] n++enc s,(w "0101")++rep (w "0101") k++[false]⟩=
      some ⟨1,true::(rep (w "0101") k++true::(rep [true] n++enc s)),(w "01010")⟩ := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using p
    have q : run0 table 8 ⟨1,true::(rep (w "0101") k++true::(rep [true] n++enc s)),(w "01010")⟩=
      some (D (k+1) n s) := by
      have rot := rotate true (w "010") k
      change [true]++rep (w "0101") k=rep (w "1010") k++[true] at rot
      have H : (w "001010101")++rep (w "0101") k++true::(rep [true] n++enc s)=(w "0010")++rep (w "1010") (k+1)++rep [true] (n+2)++enc s := by
        calc
          _ = (w "00101010")++([true]++rep (w "0101") k)++true::(rep [true] n++enc s) := by simp only [List.append_assoc]; rfl
          _ = (w "00101010")++(rep (w "1010") k++[true])++true::(rep [true] n++enc s) := by rw [rot]
          _ = _ := by simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
      change some ⟨3,(w "001010101")++rep (w "0101") k++true::(rep [true] n++enc s),[]⟩=some (D (k+1) n s)
      rw [H]; rfl
    exact ⟨k+1,n,s,live_then (live_then (live_then h g) P) q⟩

theorem entry : run0 table 69 ⟨0,[],[]⟩=some (D 0 5 .last) := rfl

theorem arbitrary (n : Nat) : ∃ t k m s, n≤t ∧ run0 table t ⟨0,[],[]⟩=some (D k m s) := by
  induction n with
  | zero => exact ⟨69,0,5,.last,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,k,m,s,ht,h⟩ := ih
    obtain ⟨k',m',s',u,hu,g⟩ := closed k m s
    exact ⟨t+u,k',m',s',by omega,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,j,s,ht,h⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project=some (D k j s) := (run_project table t start).trans h
  cases he : Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some zz =>
    have H := Agent50Zipper.zrun_sound table m hm t start zz he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

#print axioms closed
#print axioms never
end BB6.Agent7D122OddRecords
