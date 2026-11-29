import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122VariableRecords
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | v3 | v22 | v23

def p (v : V) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .v3 => none
    | .v22 => some (some ⟨false,true,4⟩)
    | .v23 => some (some ⟨true,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with | .v3 => ⟨true,true,0⟩ | _ => ⟨false,false,1⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨(match v with | .v22 => true | _ => false),true,(match v with | .v3 => 0 | _ => 5)⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,(match v with | .v3 => 5 | _ => 1)⟩)
  | 4,true => some (some ⟨false,true,(match v with | .v22 => 5 | _ => 4)⟩)
  | 5,false => some (some ⟨true,true,(match v with | .v3 => 2 | _ => 0)⟩)
  | 5,true => match v with
    | .v3 => some (some ⟨false,false,5⟩)
    | _ => none
  | _,_ => none

def U (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def recd (n : Nat) := Z n++[true]
def d : V → Nat | .v22 => 1 | _ => 2
def m : V → Nat | .v3 => 4 | .v22 => 6 | .v23 => 2
def sep (v : V) : List Bool := false::(U (d v)++[false])
def scanner : V → Fin 6 | .v3 => 5 | _ => 1
def E0 (L R : List Bool) : Z0 := ⟨4,false::L,R⟩
def E1 (L R : List Bool) : Z0 := ⟨4,[true,true,false]++L,R⟩
def Read (L R : List Bool) : Z0 := ⟨4,[false,true,false]++L,R⟩
def Live (v : V) (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 (p v) t a = some b

theorem live_run {v : V} {a b : Z0} {t : Nat} (ht : 0 < t) (h : run0 (p v) t a = some b) : Live v a b := ⟨t,ht,h⟩
theorem live_join {v : V} {a b c : Z0} (h : Live v a b) (g : Live v b c) : Live v a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem scan_one (v : V) (L R : List Bool) :
    run0 (p v) 1 ⟨scanner v,true::L,R⟩ = some ⟨scanner v,L,false::R⟩ := by cases v <;> rfl

theorem z_snoc (n : Nat) (R : List Bool) : rep [false] n++false::R = false::(rep [false] n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.cons_append,List.nil_append] at *; rw [ih]

theorem left_scan (v : V) (n : Nat) (L R : List Bool) :
    Live v (E0 (U (n+2)++false::L) R) (E0 (true::L) (recd (n+1)++R)) := by
  have h0 : run0 (p v) 2 (E0 (U (n+2)++false::L) R) =
      some ⟨scanner v,U (n+1)++false::L,false::true::R⟩ := by cases v <;> rfl
  have h1 := sweepL (p v) (scanner v) [] [] [true] [false] 1
    (scan_one v) (n+1) (false::L) (false::true::R)
  have h1' : run0 (p v) (n+1) ⟨scanner v,U (n+1)++false::L,false::true::R⟩ =
      some ⟨scanner v,false::L,false::false::(Z n++true::R)⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.cons_append,z_snoc] using h1
  have h2 : run0 (p v) 5 ⟨scanner v,false::L,false::false::(Z n++true::R)⟩ =
      some (E0 (true::L) (recd (n+1)++R)) := by
    simp only [recd,Z,rep,List.cons_append,List.nil_append,List.append_assoc]
    cases v <;> rfl
  exact live_run (by omega) (join0 (join0 h0 h1') h2)

theorem terminal_scan (v : V) (n : Nat) (R : List Bool) :
    Live v (E0 (U (n+2)) R) (E0 [true] (recd (n+1)++R)) := by
  have h0 : run0 (p v) 2 (E0 (U (n+2)) R) =
      some ⟨scanner v,U (n+1),false::true::R⟩ := by cases v <;> rfl
  have h1 := sweepL (p v) (scanner v) [] [] [true] [false] 1
    (scan_one v) (n+1) [] (false::true::R)
  have h1' : run0 (p v) (n+1) ⟨scanner v,U (n+1),false::true::R⟩ =
      some ⟨scanner v,[],false::false::(Z n++true::R)⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.append_nil,List.cons_append,z_snoc] using h1
  have h2 : run0 (p v) 5 ⟨scanner v,[],false::false::(Z n++true::R)⟩ =
      some (E0 [true] (recd (n+1)++R)) := by
    simp only [recd,Z,rep,List.cons_append,List.nil_append,List.append_assoc]
    cases v <;> rfl
  exact live_run (by omega) (join0 (join0 h0 h1') h2)

theorem left_pair (v : V) (n : Nat) (L R : List Bool) :
    Live v (E0 (U (n+2)++sep v++L) R) (E0 (true::L) (recd (d v)++recd (n+1)++R)) := by
  cases v with
  | v3 => simpa only [sep,d,U,rep,List.cons_append,List.nil_append,List.append_assoc] using live_join (left_scan .v3 n (true::true::false::L) R) (left_scan .v3 1 L (recd (n+1)++R))
  | v22 => simpa only [sep,d,U,rep,List.cons_append,List.nil_append,List.append_assoc] using live_join (left_scan .v22 n (true::false::L) R) (left_scan .v22 0 L (recd (n+1)++R))
  | v23 => simpa only [sep,d,U,rep,List.cons_append,List.nil_append,List.append_assoc] using live_join (left_scan .v23 n (true::true::false::L) R) (left_scan .v23 1 L (recd (n+1)++R))

theorem read_one (v : V) (L R : List Bool) (b : Bool) :
    run0 (p v) 5 (Read L (b::R)) = some ⟨4,[b,true,false,true]++L,R⟩ := by cases v <;> cases b <;> rfl

theorem read_edge (v : V) (R : List Bool) :
    run0 (p v) 5 (E0 [true] (false::R)) = some (Read [true] R) := by cases v <;> rfl

theorem read_loop (v : V) (n j : Nat) (L R : List Bool) :
    Live v (Read (U n++L) (recd j++R)) (E1 (U (n+j+1)++L) R) := by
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
  have h := read_edge v (recd j++R)
  have g := read_loop v 1 j [] R
  have H := live_join (live_run (by omega) h) g
  rw [show j+2=1+j+1 by omega]
  simpa only [List.append_nil,recd,Z,rep,List.cons_append,List.nil_append] using H

inductive Runs where
  | last : Nat → Runs
  | more : Nat → Runs → Runs

def encL (v : V) : Runs → List Bool
  | .last n => U (n+2)
  | .more n xs => U (n+m v)++sep v++encL v xs

def bump : Runs → Runs
  | .last n => .last (n+1)
  | .more n xs => .more (n+1) xs

theorem enc_bump (v : V) (xs : Runs) : encL v (bump xs) = true::encL v xs := by
  cases xs with
  | last n => rfl
  | more n xs =>
    unfold bump encL
    rw [show n+1+m v=n+m v+1 by omega]
    rfl

inductive Blocks where
  | nil
  | terminal
  | long : Nat → Blocks → Blocks
  | short : Nat → Blocks → Blocks

def term (v : V) : List Bool := match v with
  | .v3 => recd 2++recd 1++[false]
  | .v22 => recd 1++recd 2++[false]
  | .v23 => [false]

def encR (v : V) : Blocks → List Bool
  | .nil => [false]
  | .terminal => term v
  | .long n bs => recd (d v)++recd (n+m v)++encR v bs
  | .short n bs => recd (d v)++recd (m v-1)++recd (n+1)++encR v bs

def phase (v : V) (xs : Runs) (bs : Blocks) := E1 (encL v xs) (encR v bs)

theorem flush (v : V) (xs : Runs) (bs : Blocks) :
    ∃ ys cs, Live v (E0 (encL v (bump xs)) (encR v bs)) (phase v ys cs) := by
  induction xs generalizing bs with
  | last n =>
    have h := terminal_scan v (n+1) (encR v bs)
    have g := read_from_edge v (n+1) (encR v bs)
    exact ⟨Runs.last (n+1),bs,live_join h g⟩
  | more n xs ih =>
    have hm : 2 ≤ m v := by cases v <;> decide
    have h := left_pair v (n+m v-1) (encL v xs) (encR v bs)
    have he : n+m v-1+2=n+1+m v := by omega
    have hr : n+m v-1+1=n+m v := by omega
    rw [he,hr] at h
    obtain ⟨ys,cs,g⟩ := ih (Blocks.long n bs)
    rw [enc_bump] at g
    exact ⟨ys,cs,live_join h g⟩

def nc : V → Nat | .v3 => 12 | .v22 => 13 | .v23 => 10
def sc : V → Nat | .v3 => 10 | .v22 => 11 | .v23 => 8

theorem normal_pre (v : V) (L R : List Bool) :
    run0 (p v) (nc v) (E1 L (recd (d v)++Z (m v)++R)) =
      some (E0 (U (m v)++sep v++L) (false::R)) := by cases v <;> rfl

theorem short_pre (v : V) (L R : List Bool) :
    run0 (p v) (sc v) (E1 L (recd (d v)++recd (m v-1)++false::R)) =
      some (Read (U (m v)++sep v++L) R) := by cases v <;> rfl

theorem close_long (v : V) (xs : Runs) (n : Nat) (bs : Blocks) :
    ∃ ys cs, Live v (phase v xs (.long n bs)) (phase v ys cs) := by
  have hm : 2 ≤ m v := by cases v <;> decide
  have hn : 0 < nc v := by cases v <;> decide
  have h := normal_pre v (encL v xs) (recd n++encR v bs)
  have g := left_pair v (m v-2) (encL v xs) (recd (n+1)++encR v bs)
  rw [show m v-2+2=m v by omega,show m v-2+1=m v-1 by omega] at g
  obtain ⟨ys,cs,H⟩ := flush v xs (Blocks.short n bs)
  rw [enc_bump] at H
  have h' : Live v (phase v xs (.long n bs)) (E0 (U (m v)++sep v++encL v xs) (recd (n+1)++encR v bs)) := by
    apply live_run hn
    cases v <;> exact h
  exact ⟨ys,cs,live_join (live_join h' g) (by simpa only [encR,List.append_assoc] using H)⟩

theorem close_short (v : V) (xs : Runs) (n : Nat) (bs : Blocks) :
    ∃ ys cs, Live v (phase v xs (.short n bs)) (phase v ys cs) := by
  have hs : 0 < sc v := by cases v <;> decide
  have h := short_pre v (encL v xs) (recd n++encR v bs)
  have g := read_loop v (m v) n (sep v++encL v xs) (encR v bs)
  have G := live_join (live_run hs h) (by simpa only [List.append_assoc] using g)
  refine ⟨Runs.more (n+1) xs,bs,?_⟩
  simpa only [phase,encL,encR,recd,Z,rep,List.append_assoc,List.cons_append,List.nil_append,show m v+n+1=n+1+m v by omega] using G

theorem close_nil (v : V) (xs : Runs) : ∃ ys cs, Live v (phase v xs .nil) (phase v ys cs) := by
  cases v with
  | v3 =>
    have h : run0 (p .v3) 10 (phase .v3 xs .nil) = some (E0 (U 2++sep .v3++encL .v3 xs) [false]) := by rfl
    have g := left_pair .v3 0 (encL .v3 xs) [false]
    obtain ⟨ys,cs,H⟩ := flush .v3 xs Blocks.terminal
    rw [enc_bump] at H
    exact ⟨ys,cs,live_join (live_join (live_run (by omega) h) g) H⟩
  | v22 =>
    have h : run0 (p .v22) 8 (phase .v22 xs .nil) = some (E0 (U 3++sep .v22++encL .v22 xs) [false]) := by rfl
    have g := left_pair .v22 1 (encL .v22 xs) [false]
    obtain ⟨ys,cs,H⟩ := flush .v22 xs Blocks.terminal
    rw [enc_bump] at H
    exact ⟨ys,cs,live_join (live_join (live_run (by omega) h) g) H⟩
  | v23 =>
    have h : run0 (p .v23) 11 (phase .v23 xs .nil) = some (E0 (U 3++sep .v23++encL .v23 xs) [false]) := by rfl
    obtain ⟨ys,cs,H⟩ := flush .v23 (.more 0 xs) Blocks.nil
    exact ⟨ys,cs,live_join (live_run (by omega) h) H⟩

theorem close_terminal (v : V) (xs : Runs) : ∃ ys cs, Live v (phase v xs .terminal) (phase v ys cs) := by
  cases v with
  | v3 =>
    have h : run0 (p .v3) 14 (phase .v3 xs .terminal) = some (E0 (U 6++sep .v3++encL .v3 xs) [false]) := by rfl
    obtain ⟨ys,cs,H⟩ := flush .v3 (.more 1 xs) Blocks.nil
    exact ⟨ys,cs,live_join (live_run (by omega) h) H⟩
  | v22 =>
    have h : run0 (p .v22) 18 (phase .v22 xs .terminal) = some (E0 (U 9++sep .v22++encL .v22 xs) [false]) := by rfl
    obtain ⟨ys,cs,H⟩ := flush .v22 (.more 2 xs) Blocks.nil
    exact ⟨ys,cs,live_join (live_run (by omega) h) H⟩
  | v23 => exact close_nil .v23 xs

theorem closed (v : V) (xs : Runs) (bs : Blocks) : ∃ ys cs, Live v (phase v xs bs) (phase v ys cs) := by
  cases bs with
  | nil => exact close_nil v xs
  | terminal => exact close_terminal v xs
  | long n bs => exact close_long v xs n bs
  | short n bs => exact close_short v xs n bs

theorem entry (v : V) : run0 (p v) 24 ⟨0,[],[]⟩ = some (phase v (.last 0) .nil) := by cases v <;> rfl

theorem arbitrary (v : V) (n : Nat) : ∃ t xs bs, n ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some (phase v xs bs) := by
  induction n with
  | zero => exact ⟨24,_,_,by omega,entry v⟩
  | succ n ih =>
    obtain ⟨t,xs,bs,ht,h⟩ := ih
    obtain ⟨ys,cs,u,hu,g⟩ := closed v xs bs
    exact ⟨t+u,ys,cs,by omega,join0 h g⟩

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,xs,bs,ht,h⟩ := arbitrary v n
  have hz : (Agent50Zipper.zrun (p v) t start).map project = some (phase v xs bs) := (run_project (p v) t start).trans h
  cases he : Agent50Zipper.zrun (p v) t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound (p v) m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

namespace V3
def table := p .v3
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122VariableRecords.never .v3 m h
end V3
namespace V22
def table := p .v22
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122VariableRecords.never .v22 m h
end V22
namespace V23
def table := p .v23
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122VariableRecords.never .v23 m h
end V23
#print axioms closed
#print axioms never
end BB6.Agent29D122VariableRecords
