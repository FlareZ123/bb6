import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122RunRecordsThree
open BB6Coverage BB6Coverage.Agent31Pump

/-- Four literal partial machines with the same unary-run record calculus. -/
inductive V where | v4 | v29 | v30 | v50 | v53

def p (v : V) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .v4 => none
    | .v29 => some (some ⟨false,false,5⟩)
    | .v30 => some (some ⟨false,true,0⟩)
    | .v50 => some (some ⟨true,false,5⟩)
    | .v53 => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with | .v53 => ⟨true,false,0⟩ | _ => ⟨true,true,0⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,match v with | .v29 => 0 | .v50 => 1 | _ => 5⟩)
  | 4,true => some (some (match v with | .v30 => ⟨true,false,1⟩ | _ => ⟨false,true,0⟩))
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def ec : V → Nat | .v50 => 4 | _ => 2
def rc : V → Nat | .v50 => 7 | _ => 5

def U (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def recd (n : Nat) := Z n++[true]
def sep : List Bool := [false,true,false]
def E0 (L R : List Bool) : Z0 := ⟨4,false::L,R⟩
def E1 (L R : List Bool) : Z0 := ⟨4,[true,true,false]++L,R⟩
def Live (v : V) (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 (p v) t a = some b

theorem live_run {v : V} {a b : Z0} {t : Nat} (ht : 0 < t) (h : run0 (p v) t a = some b) : Live v a b := ⟨t,ht,h⟩
theorem live_join {v : V} {a b c : Z0} (h : Live v a b) (g : Live v b c) : Live v a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem b_one (v : V) (L R : List Bool) :
    run0 (p v) 1 ⟨5,true::L,R⟩ = some ⟨5,L,false::R⟩ := by cases v <;> rfl

theorem z_snoc (n : Nat) (R : List Bool) : rep [false] n++false::R = false::(rep [false] n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.cons_append,List.nil_append] at *; rw [ih]

theorem left_scan (v : V) (n : Nat) (L R : List Bool) :
    Live v (E0 (U (n+2)++false::L) R) (E0 (true::L) (recd (n+1)++R)) := by
  have h0 : run0 (p v) (ec v) (E0 (U (n+2)++false::L) R) =
      some ⟨5,U (n+1)++false::L,false::true::R⟩ := by cases v <;> rfl
  have h1 := sweepL (p v) 5 [] [] [true] [false] 1
    (b_one v) (n+1) (false::L) (false::true::R)
  have h1' : run0 (p v) (n+1) ⟨5,U (n+1)++false::L,false::true::R⟩ =
      some ⟨5,false::L,false::false::(Z n++true::R)⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.cons_append,z_snoc] using h1
  have h2 : run0 (p v) 5 ⟨5,false::L,false::false::(Z n++true::R)⟩ =
      some (E0 (true::L) (recd (n+1)++R)) := by
    simp only [recd,Z,rep,List.cons_append,List.nil_append,List.append_assoc]
    cases v <;> rfl
  have he : 0 < ec v := by cases v <;> decide
  exact live_run (by omega) (join0 (join0 h0 h1') h2)

theorem terminal_scan (v : V) (n : Nat) (R : List Bool) :
    Live v (E0 (U (n+2)) R) (E0 [true] (recd (n+1)++R)) := by
  have h0 : run0 (p v) (ec v) (E0 (U (n+2)) R) =
      some ⟨5,U (n+1),false::true::R⟩ := by cases v <;> rfl
  have h1 := sweepL (p v) 5 [] [] [true] [false] 1
    (b_one v) (n+1) [] (false::true::R)
  have h1' : run0 (p v) (n+1) ⟨5,U (n+1),false::true::R⟩ =
      some ⟨5,[],false::false::(Z n++true::R)⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.append_nil,List.cons_append,z_snoc] using h1
  have h2 : run0 (p v) 5 ⟨5,[],false::false::(Z n++true::R)⟩ =
      some (E0 [true] (recd (n+1)++R)) := by
    simp only [recd,Z,rep,List.cons_append,List.nil_append,List.append_assoc]
    cases v <;> rfl
  have he : 0 < ec v := by cases v <;> decide
  exact live_run (by omega) (join0 (join0 h0 h1') h2)

theorem left_pair (v : V) (n : Nat) (L R : List Bool) :
    Live v (E0 (U (n+2)++sep++L) R) (E0 (true::L) (recd 1++recd (n+1)++R)) := by
  have h := left_scan v n (true::false::L) R
  have g := left_scan v 0 L (recd (n+1)++R)
  simpa only [List.append_assoc,sep,List.cons_append,List.nil_append] using live_join h g

theorem read_one (v : V) (L R : List Bool) (b : Bool) :
    run0 (p v) (rc v) ⟨4,[false,true,false]++L,b::R⟩ = some ⟨4,[b,true,false,true]++L,R⟩ := by cases v <;> cases b <;> rfl

theorem read_edge (v : V) (R : List Bool) :
    run0 (p v) (rc v) (E0 [true] (false::R)) = some ⟨4,[false,true,false,true],R⟩ := by cases v <;> rfl

theorem read_loop (v : V) (n j : Nat) (L R : List Bool) :
    Live v ⟨4,[false,true,false]++U n++L,recd j++R⟩ (E1 (U (n+j+1)++L) R) := by
  have hr : 0 < rc v := by cases v <;> decide
  induction j generalizing n with
  | zero => exact live_run (by omega) (read_one v (U n++L) R true)
  | succ j ih =>
    have h := read_one v (U n++L) (recd j++R) false
    have g := ih (n+1)
    have H := live_join (live_run (by omega) h) g
    rw [show n+(j+1)+1=n+1+j+1 by omega]
    exact H

theorem read_from_edge (v : V) (j : Nat) (R : List Bool) :
    Live v (E0 [true] (recd (j+1)++R)) (E1 (U (j+2)) R) := by
  have hr : 0 < rc v := by cases v <;> decide
  have h := read_edge v (recd j++R)
  have g := read_loop v 1 j [] R
  have H := live_join (live_run (by omega) h) g
  rw [show j+2=1+j+1 by omega]
  simpa only [List.append_nil,recd,Z,rep,List.cons_append,List.nil_append] using H

/-- Final runs have length ≥2; nonfinal runs have length ≥4. -/
inductive Runs where
  | last : Nat → Runs
  | more : Nat → Runs → Runs

def encL : Runs → List Bool
  | .last n => U (n+2)
  | .more n xs => U (n+4)++sep++encL xs

def bump : Runs → Runs
  | .last n => .last (n+1)
  | .more n xs => .more (n+1) xs

theorem enc_bump (xs : Runs) : encL (bump xs) = true::encL xs := by cases xs <;> rfl

inductive Blocks where
  | nil : Bool → Blocks
  | terminal : Bool → Blocks
  | long : Nat → Blocks → Blocks
  | short : Nat → Blocks → Blocks

def tail (b : Bool) : List Bool := if b then [false] else []
def encR : Blocks → List Bool
  | .nil b => tail b
  | .terminal b => recd 1++recd 1++tail b
  | .long n bs => recd 1++recd (n+4)++encR bs
  | .short n bs => recd 1++recd 3++recd (n+1)++encR bs

def phase (xs : Runs) (bs : Blocks) := E1 (encL xs) (encR bs)

theorem flush (v : V) (xs : Runs) (bs : Blocks) :
    ∃ ys cs, Live v (E0 (encL (bump xs)) (encR bs)) (phase ys cs) := by
  induction xs generalizing bs with
  | last n =>
    have h := terminal_scan v (n+1) (encR bs)
    have g := read_from_edge v (n+1) (encR bs)
    exact ⟨Runs.last (n+1),bs,live_join h g⟩
  | more n xs ih =>
    have h := left_pair v (n+3) (encL xs) (encR bs)
    obtain ⟨ys,cs,g⟩ := ih (Blocks.long n bs)
    rw [enc_bump] at g
    exact ⟨ys,cs,live_join h g⟩

def tc : V → Nat | .v30 => 13 | .v53 => 15 | _ => 11
def nc : V → Nat | .v30 | .v53 => 11 | _ => 9
def sc : V → Nat | .v30 | .v53 => 9 | _ => 7
def bc : V → Nat | .v30 => 9 | _ => 7

theorem normal_pre (v : V) (L R : List Bool) :
    run0 (p v) (nc v) (E1 L ([false,true,false,false,false,false]++R)) =
      some (E0 (U 4++sep++L) (false::R)) := by cases v <;> rfl

theorem short_pre (v : V) (L R : List Bool) :
    run0 (p v) (sc v) (E1 L ([false,true,false,false,false,true,false]++R)) =
      some ⟨4,[false,true,false]++U 4++sep++L,R⟩ := by cases v <;> rfl

theorem end_pre (v : V) (L : List Bool) (b : Bool) :
    run0 (p v) (bc v) (E1 L (tail b)) = some (E0 (U 2++sep++L) [false]) := by cases v <;> cases b <;> rfl

theorem terminal_pre (v : V) (L : List Bool) (b : Bool) :
    run0 (p v) (tc v) (E1 L (recd 1++recd 1++tail b)) = some (E0 (U 6++sep++L) [false]) := by cases v <;> cases b <;> rfl

theorem closed (v : V) (xs : Runs) (bs : Blocks) :
    ∃ ys cs, Live v (phase xs bs) (phase ys cs) := by
  have hb : 0 < bc v := by cases v <;> decide
  have hn : 0 < nc v := by cases v <;> decide
  have hs : 0 < sc v := by cases v <;> decide
  cases bs with
  | nil b =>
    have h := end_pre v (encL xs) b
    have g := left_pair v 0 (encL xs) [false]
    obtain ⟨ys,cs,H⟩ := flush v xs (Blocks.terminal true)
    rw [enc_bump] at H
    exact ⟨ys,cs,live_join (live_join (live_run (by omega) h) g) H⟩
  | terminal b =>
    have ht : 0 < tc v := by cases v <;> decide
    obtain ⟨ys,cs,g⟩ := flush v (Runs.more 1 xs) (Blocks.nil true)
    exact ⟨ys,cs,live_join (live_run ht (terminal_pre v (encL xs) b)) g⟩
  | long n bs =>
    have h := normal_pre v (encL xs) (recd n++encR bs)
    have g := left_pair v 2 (encL xs) (recd (n+1)++encR bs)
    obtain ⟨ys,cs,H⟩ := flush v xs (Blocks.short n bs)
    rw [enc_bump] at H
    exact ⟨ys,cs,live_join (live_join (live_run (by omega) h) g) H⟩
  | short n bs =>
    have h := short_pre v (encL xs) (recd n++encR bs)
    have g := read_loop v 4 n (sep++encL xs) (encR bs)
    have G := live_join (live_run (by omega) h) (by simpa only [List.append_assoc] using g)
    refine ⟨Runs.more (n+1) xs,bs,?_⟩
    simpa only [phase,encL,encR,recd,Z,rep,List.append_assoc,List.cons_append,List.nil_append,show 4+n+1=n+1+4 by omega] using G

def ic : V → Nat | .v50 => 30 | _ => 24
theorem entry (v : V) : run0 (p v) (ic v) ⟨0,[],[]⟩ = some (phase (.last 0) (.nil true)) := by cases v <;> rfl

theorem arbitrary (v : V) (n : Nat) : ∃ t xs bs, n ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some (phase xs bs) := by
  induction n with
  | zero => exact ⟨ic v,_,_,by omega,entry v⟩
  | succ n ih =>
    obtain ⟨t,xs,bs,ht,h⟩ := ih
    obtain ⟨ys,cs,u,hu,g⟩ := closed v xs bs
    exact ⟨t+u,ys,cs,by omega,join0 h g⟩

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,xs,bs,ht,h⟩ := arbitrary v n
  have hz : (Agent50Zipper.zrun (p v) t start).map project = some (phase xs bs) := (run_project (p v) t start).trans h
  cases he : Agent50Zipper.zrun (p v) t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound (p v) m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

namespace V4
def table := p .v4
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122RunRecordsThree.never .v4 m h
end V4
namespace V29
def table := p .v29
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122RunRecordsThree.never .v29 m h
end V29
namespace V30
def table := p .v30
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122RunRecordsThree.never .v30 m h
end V30
namespace V50
def table := p .v50
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122RunRecordsThree.never .v50 m h
end V50
namespace V53
def table := p .v53
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122RunRecordsThree.never .v53 m h
end V53
#print axioms closed
#print axioms never
end BB6.Agent29D122RunRecordsThree
