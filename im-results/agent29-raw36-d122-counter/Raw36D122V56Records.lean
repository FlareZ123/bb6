import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D122V56
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact residual `1RB0RE_1RC0LB_0RD1RF_0LD1RE_1LB0RF_1RA---`.
C1 is defined and F1, the only hole, is never consulted. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

def U (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def recd (n : Nat) := Z n++[true]
def sep : List Bool := [false,true,false]
def E0 (L R : List Bool) : Z0 := ⟨4,false::L,R⟩
def E1 (L R : List Bool) : Z0 := ⟨4,[true,true,false]++L,R⟩
def Live (a b : Z0) : Prop := ∃ t, 0<t ∧ run0 table t a=some b

theorem live_run {a b : Z0} {t : Nat} (ht : 0<t) (h : run0 table t a=some b) : Live a b := ⟨t,ht,h⟩
theorem live_join {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem b_one (L R : List Bool) : run0 table 1 ⟨1,true::L,R⟩=some ⟨1,L,false::R⟩ := rfl

theorem z_snoc (n : Nat) (R : List Bool) : rep [false] n++false::R=false::(rep [false] n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.cons_append,List.nil_append] at *; rw [ih]

theorem left_scan (n : Nat) (L R : List Bool) :
    Live (E0 (U (n+2)++false::L) R) (E0 (true::L) (recd (n+1)++R)) := by
  have h0 : run0 table 2 (E0 (U (n+2)++false::L) R)=
      some ⟨1,U (n+1)++false::L,false::true::R⟩ := rfl
  have h1 := sweepL table 1 [] [] [true] [false] 1 b_one (n+1) (false::L) (false::true::R)
  have h1' : run0 table (n+1) ⟨1,U (n+1)++false::L,false::true::R⟩=
      some ⟨1,false::L,false::false::(Z n++true::R)⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.cons_append,z_snoc] using h1
  have h2 : run0 table 5 ⟨1,false::L,false::false::(Z n++true::R)⟩=
      some (E0 (true::L) (recd (n+1)++R)) := by
    simp only [recd,Z,rep,List.cons_append,List.nil_append,List.append_assoc]
    rfl
  exact live_run (by omega) (join0 (join0 h0 h1') h2)

theorem terminal_scan (n : Nat) (R : List Bool) :
    Live (E0 (U (n+2)) R) (E0 [true] (recd (n+1)++R)) := by
  have h0 : run0 table 2 (E0 (U (n+2)) R)=
      some ⟨1,U (n+1),false::true::R⟩ := rfl
  have h1 := sweepL table 1 [] [] [true] [false] 1 b_one (n+1) [] (false::true::R)
  have h1' : run0 table (n+1) ⟨1,U (n+1),false::true::R⟩=
      some ⟨1,[],false::false::(Z n++true::R)⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.cons_append,List.append_nil,z_snoc] using h1
  have h2 : run0 table 5 ⟨1,[],false::false::(Z n++true::R)⟩=
      some (E0 [true] (recd (n+1)++R)) := by
    simp only [recd,Z,rep,List.cons_append,List.nil_append,List.append_assoc]
    rfl
  exact live_run (by omega) (join0 (join0 h0 h1') h2)

theorem left_pair (n : Nat) (L R : List Bool) :
    Live (E0 (U (n+2)++sep++L) R) (E0 (true::L) (recd 1++recd (n+1)++R)) := by
  have h := left_scan n (true::false::L) R
  have g := left_scan 0 L (recd (n+1)++R)
  simpa only [List.append_assoc,sep,List.cons_append,List.nil_append] using live_join h g

theorem read_one (L R : List Bool) (b : Bool) :
    run0 table 5 ⟨4,[false,true,false]++L,b::R⟩=some ⟨4,[b,true,false,true]++L,R⟩ := by cases b <;> rfl

theorem read_edge (R : List Bool) :
    run0 table 5 (E0 [true] (false::R))=some ⟨4,[false,true,false,true],R⟩ := rfl

theorem read_loop (n j : Nat) (L R : List Bool) :
    Live ⟨4,[false,true,false]++U n++L,recd j++R⟩ (E1 (U (n+j+1)++L) R) := by
  induction j generalizing n with
  | zero => exact live_run (by omega) (read_one (U n++L) R true)
  | succ j ih =>
    have h := read_one (U n++L) (recd j++R) false
    have g := ih (n+1)
    have H := live_join (live_run (by omega) h) g
    rw [show n+(j+1)+1=n+1+j+1 by omega]
    exact H

theorem read_from_edge (j : Nat) (R : List Bool) :
    Live (E0 [true] (recd (j+1)++R)) (E1 (U (j+2)) R) := by
  have h := read_edge (recd j++R)
  have g := read_loop 1 j [] R
  have H := live_join (live_run (by omega) h) g
  rw [show j+2=1+j+1 by omega]
  simpa only [List.append_nil,recd,Z,rep,List.cons_append,List.nil_append] using H

/-- Final run ≥2; nonfinal runs ≥8. -/
inductive Runs where
  | last : Nat → Runs
  | more : Nat → Runs → Runs

def encL : Runs → List Bool
  | .last n => U (n+2)
  | .more n xs => U (n+8)++sep++encL xs

def bump : Runs → Runs
  | .last n => .last (n+1)
  | .more n xs => .more (n+1) xs

theorem enc_bump (xs : Runs) : encL (bump xs)=true::encL xs := by cases xs <;> rfl

/-- Right words: (1,k≥8), (1,5,j≥3), optionally terminal (1,2).
Both explicit trailing zero and implicit blank are admitted. -/
inductive Blocks where
  | nil : Bool → Blocks
  | terminal : Bool → Blocks
  | long : Nat → Blocks → Blocks
  | short : Nat → Blocks → Blocks

def tail (b : Bool) : List Bool := if b then [false] else []
def encR : Blocks → List Bool
  | .nil b => tail b
  | .terminal b => recd 1++recd 2++tail b
  | .long n bs => recd 1++recd (n+8)++encR bs
  | .short n bs => recd 1++recd 5++recd (n+3)++encR bs

def phase (xs : Runs) (bs : Blocks) := E1 (encL xs) (encR bs)

theorem flush (xs : Runs) (bs : Blocks) :
    ∃ ys cs, Live (E0 (encL (bump xs)) (encR bs)) (phase ys cs) := by
  induction xs generalizing bs with
  | last n =>
    have h := terminal_scan (n+1) (encR bs)
    have g := read_from_edge (n+1) (encR bs)
    exact ⟨Runs.last (n+1),bs,live_join h g⟩
  | more n xs ih =>
    have h := left_pair (n+7) (encL xs) (encR bs)
    obtain ⟨ys,cs,g⟩ := ih (Blocks.long n bs)
    rw [enc_bump] at g
    exact ⟨ys,cs,live_join h g⟩

/-- Finite context-preserving preludes include C1=1RF and A1=0RE. -/
theorem normal_pre (L R : List Bool) :
    run0 table 13 (E1 L ([false,true,false,false,false,false,false,false]++R))=
      some (E0 (U 6++sep++L) (false::R)) := rfl

theorem short_pre (L R : List Bool) :
    run0 table 11 (E1 L ([false,true,false,false,false,false,false,true,false]++R))=
      some ⟨4,[false,true,false]++U 6++sep++L,R⟩ := rfl

theorem end_pre (L : List Bool) (b : Bool) :
    run0 table 8 (E1 L (tail b))=some (E0 (U 3++sep++L) [false]) := by cases b <;> rfl

theorem terminal_pre (L : List Bool) (b : Bool) :
    run0 table 18 (E1 L (recd 1++recd 2++tail b))=some (E0 (U 9++sep++L) [false]) := by cases b <;> rfl

theorem closed (xs : Runs) (bs : Blocks) : ∃ ys cs, Live (phase xs bs) (phase ys cs) := by
  cases bs with
  | nil b =>
    have h := end_pre (encL xs) b
    have g := left_pair 1 (encL xs) [false]
    obtain ⟨ys,cs,H⟩ := flush xs (Blocks.terminal true)
    rw [enc_bump] at H
    exact ⟨ys,cs,live_join (live_join (live_run (by omega) h) g) H⟩
  | terminal b =>
    obtain ⟨ys,cs,g⟩ := flush (Runs.more 0 xs) (Blocks.nil true)
    exact ⟨ys,cs,live_join (live_run (by omega) (terminal_pre (encL xs) b)) g⟩
  | long n bs =>
    have h := normal_pre (encL xs) (recd (n+2)++encR bs)
    have g := left_pair 4 (encL xs) (recd (n+3)++encR bs)
    obtain ⟨ys,cs,H⟩ := flush xs (Blocks.short n bs)
    rw [enc_bump] at H
    exact ⟨ys,cs,live_join (live_join (live_run (by omega) h) g) H⟩
  | short n bs =>
    have h := short_pre (encL xs) (recd (n+2)++encR bs)
    have g := read_loop 6 (n+2) (sep++encL xs) (encR bs)
    have G := live_join (live_run (by omega) h) (by simpa only [List.append_assoc] using g)
    refine ⟨Runs.more (n+1) xs,bs,?_⟩
    simpa only [phase,encL,encR,recd,Z,rep,List.append_assoc,List.cons_append,List.nil_append,show 6+(n+2)+1=n+1+8 by omega] using G

theorem entry : run0 table 24 ⟨0,[],[]⟩=some (phase (.last 0) (.nil true)) := rfl

theorem arbitrary (n : Nat) : ∃ t xs bs, n≤t ∧ run0 table t ⟨0,[],[]⟩=some (phase xs bs) := by
  induction n with
  | zero => exact ⟨24,_,_,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,xs,bs,ht,h⟩ := ih
    obtain ⟨ys,cs,u,hu,g⟩ := closed xs bs
    exact ⟨t+u,ys,cs,by omega,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,xs,bs,ht,h⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project=some (phase xs bs) := (run_project table t start).trans h
  cases he : Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound table m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

#print axioms closed
#print axioms never
end BB6.Agent7D122V56
