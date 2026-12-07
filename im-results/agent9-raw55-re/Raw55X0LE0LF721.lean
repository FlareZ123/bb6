import SweepPumping
import OneHoleFirstQuery
/-! Exact arbitrary-length gap-parser and finite language inclusion certificate for frozen Raw55 X0LE_8_0LF row 721. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE721
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def zeros (n : Nat) : List Bool := List.replicate n false
theorem replicate_add_false (m n : Nat) : List.replicate (m+n) false = List.replicate m false ++ List.replicate n false := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,List.replicate_succ',List.replicate_succ',ih,List.append_assoc]

def enc : List Nat → List Bool
  | [] => []
  | g::gs => zeros g ++ true::enc gs
def eff (off : Nat) : List Nat → List Bool
  | [] => []
  | g::gs => enc ((g-off)::gs)

def A (L R : List Bool) : Z0 := ⟨0,false::L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def frame (L : List Bool) (off : Nat) (w : List Nat) : Z0 :=
  A L (eff off w).tail

def lx : List Bool := [true,true,true]
def ly : List Bool := [true,false,true,true]
def lz : List Bool := [true,false,true,false,true,true]
def ox : List Bool := [false,false,false]
def oy : List Bool := [false,true,false,false]
def oz : List Bool := [false,true,false,true,false,false]

theorem x_forward (L R : List Bool) :
    run0 table 3 (A L (true::false::false::R)) = some (A (lx++L) R) := by rfl
theorem x_end (L : List Bool) :
    run0 table 3 (A L [true]) = some (A (lx++L) []) := by rfl
theorem y_forward (L R : List Bool) :
    run0 table 6 (A L (false::false::true::false::R)) = some (A (ly++L) R) := by rfl
theorem y_end (L : List Bool) :
    run0 table 6 (A L [false,false,true]) = some (A (ly++L) []) := by rfl
theorem z_forward (L R : List Bool) :
    run0 table 8 (A L (false::true::false::false::true::false::R)) = some (A (lz++L) R) := by rfl
theorem z_end (L : List Bool) :
    run0 table 8 (A L [false,true,false,false,true]) = some (A (lz++L) []) := by rfl
theorem x_reverse (L R : List Bool) :
    run0 table 3 (E (lx++L) R) = some (E L (ox++R)) := by rfl
theorem y_reverse (L R : List Bool) :
    run0 table 4 (E (ly++L) R) = some (E L (oy++R)) := by rfl
theorem z_reverse (L R : List Bool) :
    run0 table 6 (E (lz++L) R) = some (E L (oz++R)) := by rfl
theorem d_terminal (L R : List Bool) :
    run0 table 9 (A L (false::false::false::R)) =
      some (E L ([true,false,false,true]++R)) := by rfl
theorem d_end (L : List Bool) :
    run0 table 9 (A L []) = some (E L [true,false,false,true]) := by rfl
theorem f_terminal (L R : List Bool) :
    run0 table 5 (A L (true::true::R)) = some (E L ([false,false,true]++R)) := by rfl
theorem reset (R : List Bool) :
    run0 table 3 (E [true] R) = some (A [true] (false::R)) := by rfl

def go (off z : Nat) (w : List Nat) : Option (List Nat) :=
  match w with
  | [] => some [z,2]
  | g::gs =>
    match g-off with
    | 0 => none
    | 1 => match gs with
      | 0::rest => some ((z+2)::rest)
      | 1::_ => none
      | [] => some [z+3,2]
      | (h+2)::rest => go 1 (z+3) ((h+2)::rest)
    | 2 => match gs with
      | 2::rest => (go 0 2 rest).map (fun v => (z+1)::1::v)
      | _ => none
    | 3 => (go 0 2 gs).map (fun v => (z+1)::v)
    | k+4 => some (z::2::k::gs)
termination_by w.length
decreasing_by all_goals simp_wf <;> omega

theorem go_head (off z g : Nat) (gs v : List Nat)
    (h : go off z (g::gs) = some v) : off < g := by
  by_cases hn : off < g
  · exact hn
  · have he : g-off=0 := by omega
    rw [go.eq_def] at h
    simp only [he] at h
    contradiction

theorem seed : run0 table 11 ⟨0,[],[]⟩ = some (frame [true] 0 [1,2]) := by rfl


theorem y_bridge (L : List Bool) (g off : Nat) (gs v : List Nat)
    (he : g-off=3) (hs : go 0 2 gs = some v) :
    run0 table 6 (frame L off (g::gs)) = some (frame (ly++L) 0 gs) := by
  cases gs with
  | nil => simpa [frame,eff,enc,zeros,he] using y_end L
  | cons a rest =>
    have ha := go_head 0 2 a rest v hs
    cases a with
    | zero => omega
    | succ k =>
      simpa [frame,eff,enc,zeros,he,List.replicate_succ] using
        y_forward L (zeros k ++ true::enc rest)

theorem z_bridge (L : List Bool) (g off : Nat) (gs v : List Nat)
    (he : g-off=2) (hs : go 0 2 gs = some v) :
    run0 table 8 (frame L off (g::2::gs)) = some (frame (lz++L) 0 gs) := by
  cases gs with
  | nil => simpa [frame,eff,enc,zeros,he] using z_end L
  | cons a rest =>
    have ha := go_head 0 2 a rest v hs
    cases a with
    | zero => omega
    | succ k =>
      simpa [frame,eff,enc,zeros,he,List.replicate_succ] using
        z_forward L (zeros k ++ true::enc rest)

theorem x_bridge (L : List Bool) (g off k : Nat) (gs : List Nat)
    (he : g-off=1) :
    run0 table 3 (frame L off (g::(k+2)::gs)) =
      some (frame (lx++L) 1 ((k+2)::gs)) := by
  have hh : k+2-1=k+1 := by omega
  simpa [frame,eff,enc,zeros,he,hh,List.replicate_succ] using
    x_forward L (zeros k ++ true::enc gs)

theorem scan_sound (w : List Nat) (off z : Nat) (v : List Nat) (L : List Bool)
    (h : go off z w = some v) :
    ∃ n R, 0<n ∧ run0 table n (frame L off w) = some (E L R) ∧
      enc v = zeros z ++ R := by
  generalize hlen : w.length = len
  induction len using Nat.strongRecOn generalizing w off z v L with
  | ind len ih =>
    cases w with
    | nil =>
      rw [go.eq_def] at h
      have hv : v=[z,2] := (Option.some.inj h).symm
      subst v
      exact ⟨9,[true,false,false,true],by decide,d_end L,by simp [enc,zeros]⟩
    | cons g gs =>
      have hg := go_head off z g gs v h
      by_cases h1 : g-off=1
      · rw [go.eq_def] at h
        simp only [h1] at h
        cases gs with
        | nil =>
          have hv : v=[z+3,2] := (Option.some.inj h).symm
          subst v
          have hf : run0 table 3 (frame L off [g]) = some (A (lx++L) []) := by
            simpa [frame,eff,enc,zeros,h1] using x_end L
          exact ⟨15,ox++[true,false,false,true],by decide,
            join0 hf (join0 (d_end (lx++L)) (x_reverse L [true,false,false,true])),
            by simp [enc,ox,zeros,replicate_add_false,List.append_assoc]⟩
        | cons a rest =>
          cases a with
          | zero =>
            have hv : v=(z+2)::rest := (Option.some.inj h).symm
            subst v
            exact ⟨5,[false,false,true]++enc rest,by decide,
              by simpa [frame,eff,enc,zeros,h1] using f_terminal L (enc rest),
              by simp [enc,zeros,replicate_add_false,List.append_assoc]⟩
          | succ a =>
            cases a with
            | zero => contradiction
            | succ k =>
              have hs : go 1 (z+3) ((k+2)::rest) = some v := h
              obtain ⟨n,R,hn,hr,henc⟩ := ih ((k+2)::rest).length (by simp at hlen ⊢; omega) ((k+2)::rest) 1 (z+3) v (lx++L) hs rfl
              exact ⟨3+n+3,ox++R,by omega,
                join0 (join0 (x_bridge L g off k rest h1) hr) (x_reverse L R),
                by simpa [ox,zeros,replicate_add_false,List.append_assoc] using henc⟩
      · by_cases h2 : g-off=2
        · rw [go.eq_def] at h
          simp only [h2] at h
          cases gs with
          | nil => contradiction
          | cons a rest =>
            by_cases ha : a=2
            · subst a
              cases hs : go 0 2 rest with
              | none => simp [hs] at h
              | some u =>
                have hv : v=(z+1)::1::u := by simpa [hs] using h.symm
                subst v
                obtain ⟨n,R,hn,hr,henc⟩ := ih rest.length (by simp at hlen; omega) rest 0 2 u (lz++L) hs rfl
                exact ⟨8+n+6,oz++R,by omega,
                  join0 (join0 (z_bridge L g off rest u h2 hs) hr) (z_reverse L R),
                  by simp [enc,henc,oz,zeros,replicate_add_false,List.append_assoc]⟩
            · cases a with
              | zero => contradiction
              | succ a =>
                cases a with
                | zero => contradiction
                | succ a =>
                  cases a with
                  | zero => exact False.elim (ha rfl)
                  | succ a => contradiction
        · by_cases h3 : g-off=3
          · rw [go.eq_def] at h
            simp only [h3] at h
            cases hs : go 0 2 gs with
            | none => simp [hs] at h
            | some u =>
              have hv : v=(z+1)::u := by simpa [hs] using h.symm
              subst v
              obtain ⟨n,R,hn,hr,henc⟩ := ih gs.length (by simp at hlen; omega) gs 0 2 u (ly++L) hs rfl
              exact ⟨6+n+4,oy++R,by omega,
                join0 (join0 (y_bridge L g off gs u h3 hs) hr) (y_reverse L R),
                by simp [enc,henc,oy,zeros,replicate_add_false,List.append_assoc]⟩
          · have he : g-off=(g-off-4)+4 := by omega
            let k := g-off-4
            have hk : g-off=k+4 := he
            rw [go.eq_def] at h
            simp only [hk] at h
            have hv : v=z::2::k::gs := (Option.some.inj h).symm
            subst v
            exact ⟨9,[true,false,false,true]++(zeros k ++ true::enc gs),by decide,
              by simpa [frame,eff,enc,zeros,hk,replicate_add_false,List.replicate_succ] using
                d_terminal L (zeros k ++ true::enc gs),
              by simp [enc,zeros,List.append_assoc]⟩


structure DFA where
  edges : Nat → List (Nat × Nat)
  final : Nat → Bool

def next (d : DFA) (i g : Nat) : Option Nat := (d.edges i).lookup g

def walk (d : DFA) (i : Nat) : List Nat → Option Nat
  | [] => some i
  | g::gs => (next d i g).bind (fun j => walk d j gs)

def accept (d : DFA) (i : Nat) (w : List Nat) : Bool :=
  (walk d i w).elim false d.final

theorem next_mem (d : DFA) (i g j : Nat) (h : next d i g = some j) :
    (g,j) ∈ d.edges i := by
  obtain ⟨l,r,he,_⟩ := List.lookup_eq_some_iff.mp h
  rw [he]
  simp

theorem walk_append (d : DFA) (i : Nat) (u v : List Nat) :
    walk d i (u++v) = (walk d i u).bind (fun j => walk d j v) := by
  induction u generalizing i with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append,walk]
    cases h : next d i g with
    | none => rfl
    | some j => exact ih j

theorem accept_prepend (d : DFA) (i j : Nat) (u v : List Nat)
    (hu : walk d i u = some j) (hv : accept d j v = true) :
    accept d i (u++v) = true := by
  unfold accept
  rw [walk_append,hu]
  exact hv

theorem accept_cons (d : DFA) (i g : Nat) (gs : List Nat)
    (h : accept d i (g::gs) = true) :
    ∃ j, next d i g = some j ∧ accept d j gs = true := by
  cases hnext : next d i g with
  | none => simp [accept,walk,hnext] at h
  | some j => exact ⟨j,rfl,by simpa [accept,walk,hnext] using h⟩

def subCheck (d : DFA) (S : List (Nat × Nat)) (p : Nat × Nat) : Bool :=
  (!d.final p.1 || d.final p.2) &&
    (d.edges p.1).all (fun e =>
      match next d p.2 e.1 with
      | none => false
      | some o => S.contains (e.2,o))

theorem sub_sound (d : DFA) (S : List (Nat × Nat))
    (hS : ∀ p ∈ S, subCheck d S p = true)
    (w : List Nat) (i o : Nat) (hp : (i,o) ∈ S)
    (ha : accept d i w = true) : accept d o w = true := by
  induction w generalizing i o with
  | nil =>
    have hc := Bool.and_eq_true_iff.mp (hS (i,o) hp)
    have hi : d.final i = true := ha
    simpa [accept,walk,hi] using hc.1
  | cons g gs ih =>
    have hc := Bool.and_eq_true_iff.mp (hS (i,o) hp)
    obtain ⟨j,hj,hgs⟩ := accept_cons d i g gs ha
    have hm := next_mem d i g j hj
    have he := List.all_eq_true.mp hc.2 (g,j) hm
    cases ho : next d o g with
    | none => simp [ho] at he
    | some k =>
      have hs : (j,k) ∈ S := List.contains_iff_mem.mp (by simpa [ho] using he)
      have hr := ih j k hs hgs
      simpa [accept,walk,ho] using hr

structure GState where
  i : Nat
  o : Nat
  off : Nat
  z : Nat
  guard : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr


def outSub (d : DFA) (S : List (Nat × Nat)) (i o : Nat) (pre : List Nat) : Bool :=
  match walk d o pre with
  | none => false
  | some o' => S.contains (i,o')

def outGood (d : DFA) (C : List GState) (i o off z guard : Nat) (pre : List Nat) : Bool :=
  match walk d o pre with
  | none => false
  | some o' => decide ((⟨i,o',off,z,guard⟩ : GState) ∈ C)

theorem outSub_sound (d : DFA) (S : List (Nat × Nat))
    (hS : ∀ p ∈ S, subCheck d S p = true)
    (i o : Nat) (pre w : List Nat) (h : outSub d S i o pre = true)
    (ha : accept d i w = true) : accept d o (pre++w) = true := by
  cases ho : walk d o pre with
  | none => simp [outSub,ho] at h
  | some j =>
    have hm : (i,j) ∈ S := List.contains_iff_mem.mp (by simpa [outSub,ho] using h)
    exact accept_prepend d o j pre w ho (sub_sound d S hS w i j hm ha)

theorem outGood_mem (d : DFA) (C : List GState) (i o off z guard : Nat)
    (pre : List Nat) (h : outGood d C i o off z guard pre = true) :
    ∃ j, walk d o pre = some j ∧ (⟨i,j,off,z,guard⟩ : GState) ∈ C := by
  cases ho : walk d o pre with
  | none => simp [outGood,ho] at h
  | some j =>
    exact ⟨j,rfl,of_decide_eq_true (by simpa [outGood,ho] using h)⟩

def edgeCheck (d : DFA) (C : List GState) (S : List (Nat × Nat))
    (r : GState) (e : Nat × Nat) : Bool :=
  if e.1 < r.guard then true else
    match e.1-r.off with
    | 0 => false
    | 1 =>
      (d.edges e.2).all (fun f =>
        if f.1=0 then outSub d S f.2 r.o [r.z+2]
        else f.1 != 1) &&
      decide ((⟨e.2,r.o,1,r.z+3,2⟩ : GState) ∈ C)
    | 2 =>
      !d.final e.2 &&
      (d.edges e.2).all (fun f =>
        (f.1 == 2) && outGood d C f.2 r.o 0 2 0 [r.z+1,1])
    | 3 => outGood d C e.2 r.o 0 2 0 [r.z+1]
    | k+4 => outSub d S e.2 r.o [r.z,2,k]

def goodCheck (d : DFA) (C : List GState) (S : List (Nat × Nat)) (r : GState) : Bool :=
  (!d.final r.i || accept d r.o [r.z,2]) &&
  (d.edges r.i).all (edgeCheck d C S r)

def guardOK (g : Nat) : List Nat → Prop
  | [] => True
  | a::_ => g ≤ a



theorem good_sound (d : DFA) (C : List GState) (S : List (Nat × Nat))
    (hC : ∀ r ∈ C, goodCheck d C S r = true)
    (hS : ∀ p ∈ S, subCheck d S p = true)
    (w : List Nat) (i o off z guard : Nat)
    (hm : (⟨i,o,off,z,guard⟩ : GState) ∈ C)
    (ha : accept d i w = true) (hg : guardOK guard w) :
    ∃ v, go off z w = some v ∧ accept d o v = true := by
  generalize hlen : w.length = len
  induction len using Nat.strongRecOn generalizing w i o off z guard with
  | ind len ih =>
    have hc := Bool.and_eq_true_iff.mp (hC _ hm)
    cases w with
    | nil =>
      have hi : d.final i = true := ha
      exact ⟨[z,2],by rw [go.eq_def],by simpa [hi] using hc.1⟩
    | cons g gs =>
      obtain ⟨j,hj,hgs⟩ := accept_cons d i g gs ha
      have hedge := List.all_eq_true.mp hc.2 (g,j) (next_mem d i g j hj)
      have hh : guard ≤ g := hg
      have hng : ¬g < guard := by omega
      change (if g < guard then true else
        match g-off with
        | 0 => false
        | 1 => (d.edges j).all (fun f =>
            if f.1=0 then outSub d S f.2 o [z+2] else f.1 != 1) &&
          decide ((⟨j,o,1,z+3,2⟩ : GState) ∈ C)
        | 2 => !d.final j && (d.edges j).all (fun f =>
            (f.1 == 2) && outGood d C f.2 o 0 2 0 [z+1,1])
        | 3 => outGood d C j o 0 2 0 [z+1]
        | k+4 => outSub d S j o [z,2,k]) = true at hedge
      rw [if_neg hng] at hedge
      by_cases h0 : g-off=0
      · simp [h0] at hedge
      · by_cases h1 : g-off=1
        · simp only [h1] at hedge
          have hp := Bool.and_eq_true_iff.mp hedge
          have hmem : (⟨j,o,1,z+3,2⟩ : GState) ∈ C := of_decide_eq_true hp.2
          cases gs with
          | nil =>
            obtain ⟨v,hv,hacc⟩ := ih 0 (by simp at hlen; omega) [] j o 1 (z+3) 2 hmem hgs trivial rfl
            have he : v=[z+3,2] := by rw [go.eq_def] at hv; exact (Option.some.inj hv).symm
            subst v
            exact ⟨[z+3,2],by rw [go.eq_def]; simp only [h1],hacc⟩
          | cons a rest =>
            obtain ⟨k,hk,hrest⟩ := accept_cons d j a rest hgs
            have he := List.all_eq_true.mp hp.1 (a,k) (next_mem d j a k hk)
            cases a with
            | zero =>
              have hs : outSub d S k o [z+2] = true := by simpa using he
              exact ⟨(z+2)::rest,by rw [go.eq_def]; simp only [h1],
                outSub_sound d S hS k o [z+2] rest hs hrest⟩
            | succ a =>
              cases a with
              | zero => simp at he
              | succ a =>
                obtain ⟨v,hv,hacc⟩ := ih ((a+2)::rest).length
                  (by simp at hlen ⊢; omega) ((a+2)::rest) j o 1 (z+3) 2
                  hmem hgs (by simp [guardOK]) rfl
                exact ⟨v,by rw [go.eq_def]; simp only [h1]; exact hv,hacc⟩
        · by_cases h2 : g-off=2
          · simp only [h2] at hedge
            have hp := Bool.and_eq_true_iff.mp hedge
            cases gs with
            | nil =>
              have hjf : d.final j = true := hgs
              simp [hjf] at hp
            | cons a rest =>
              obtain ⟨k,hk,hrest⟩ := accept_cons d j a rest hgs
              have he := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp.2 (a,k) (next_mem d j a k hk))
              have ha2 : a=2 := by simpa using he.1
              subst a
              obtain ⟨o',hw,hm'⟩ := outGood_mem d C k o 0 2 0 [z+1,1] he.2
              obtain ⟨v,hv,hacc⟩ := ih rest.length
                (by simp at hlen; omega) rest k o' 0 2 0 hm' hrest
                (by cases rest <;> simp [guardOK]) rfl
              exact ⟨(z+1)::1::v,by rw [go.eq_def]; simp only [h2,hv]; rfl,
                accept_prepend d o o' [z+1,1] v hw hacc⟩
          · by_cases h3 : g-off=3
            · simp only [h3] at hedge
              obtain ⟨o',hw,hm'⟩ := outGood_mem d C j o 0 2 0 [z+1] hedge
              obtain ⟨v,hv,hacc⟩ := ih gs.length
                (by simp at hlen; omega) gs j o' 0 2 0 hm' hgs
                (by cases gs <;> simp [guardOK]) rfl
              exact ⟨(z+1)::v,by rw [go.eq_def]; simp only [h3,hv]; rfl,
                accept_prepend d o o' [z+1] v hw hacc⟩
            · let k := g-off-4
              have he : g-off=k+4 := by dsimp [k]; omega
              simp only [he] at hedge
              exact ⟨z::2::k::gs,by rw [go.eq_def]; simp only [he],
                outSub_sound d S hS j o [z,2,k] gs hedge hgs⟩

def edgesData : Array (List (Nat × Nat)) := #[
  [(1,1), (2,2), (3,3), (8,4)],
  [(2,5)],
  [(2,6)],
  [(1,7), (2,8), (3,9), (10,10)],
  [(2,11)],
  [],
  [(4,12)],
  [(2,13)],
  [(2,14)],
  [(1,15), (2,16), (3,17), (11,18), (12,19), (17,20)],
  [(2,21)],
  [],
  [(2,22)],
  [(2,23)],
  [(6,24)],
  [(2,25)],
  [(2,26)],
  [(1,27), (2,28), (3,29), (11,30), (12,31), (17,32)],
  [(2,33)],
  [(1,34), (2,35), (3,36), (10,37)],
  [(2,38)],
  [],
  [],
  [(0,87)],
  [(2,92)],
  [(2,99)],
  [(7,100), (8,101), (13,102)],
  [(2,103)],
  [(2,104)],
  [(1,105), (2,106), (3,107), (11,108), (12,109), (17,110)],
  [(2,111)],
  [(1,112), (2,113), (3,114), (10,115)],
  [(2,116)],
  [(4,117)],
  [(2,118)],
  [(2,119)],
  [(1,120), (2,121), (3,122), (17,123)],
  [(2,124)],
  [],
  [],
  [],
  [(4,47)],
  [(2,48)],
  [(2,49)],
  [(1,50), (2,51), (3,52), (17,53)],
  [(2,54)],
  [],
  [(2,63)],
  [(2,64)],
  [(6,65)],
  [(2,66)],
  [(2,67)],
  [(1,68), (2,69), (3,70), (11,71), (12,72), (17,73)],
  [(2,74)],
  [],
  [(2,75)],
  [(2,76)],
  [(6,77)],
  [(2,78)],
  [(2,79)],
  [(1,80), (2,81), (3,82), (11,83), (12,84), (17,85)],
  [(2,86)],
  [],
  [],
  [(0,137)],
  [(2,138)],
  [(2,139)],
  [(13,140)],
  [(2,141)],
  [(2,142)],
  [(1,143), (2,144), (3,145), (11,146), (12,147), (17,148)],
  [(2,149)],
  [(1,150), (2,151), (3,152), (10,153)],
  [(2,154)],
  [],
  [],
  [(0,155)],
  [(2,156)],
  [(2,157)],
  [(13,158)],
  [(2,159)],
  [(2,160)],
  [(1,161), (2,162), (3,163), (11,164), (12,165), (17,166)],
  [(2,167)],
  [(1,168), (2,169), (3,170), (10,171)],
  [(2,172)],
  [],
  [(2,39)],
  [(2,40)],
  [(2,41)],
  [(1,42), (2,43), (3,44), (10,45)],
  [(2,46)],
  [],
  [(4,55)],
  [(2,56)],
  [(2,57)],
  [(1,58), (2,59), (3,60), (17,61)],
  [(2,62)],
  [],
  [(2,88), (3,89), (4,90), (9,91)],
  [(2,93)],
  [(1,94), (2,95), (3,96), (10,97)],
  [(2,98)],
  [(2,99)],
  [(7,100), (8,101), (13,102)],
  [(2,103)],
  [(2,104)],
  [(1,105), (2,106), (3,107), (11,108), (12,109), (17,110)],
  [(2,111)],
  [(1,112), (2,113), (3,114), (10,115)],
  [(2,116)],
  [(4,117)],
  [(2,118)],
  [(2,119)],
  [(1,120), (2,121), (3,122), (17,123)],
  [(2,124)],
  [],
  [(2,125)],
  [(2,126)],
  [(6,127)],
  [(2,128)],
  [(2,129)],
  [(1,130), (2,131), (3,132), (11,133), (12,134), (17,135)],
  [(2,136)],
  [],
  [],
  [(0,173)],
  [(2,174)],
  [(2,175)],
  [(13,176)],
  [(2,177)],
  [(2,178)],
  [(1,179), (2,180), (3,181), (11,182), (12,183), (17,184)],
  [(2,185)],
  [(1,186), (2,187), (3,188), (10,189)],
  [(2,190)],
  [],
  [(2,39)],
  [],
  [(2,88)],
  [(2,98)],
  [(2,99)],
  [(7,100), (8,101), (13,102)],
  [(2,103)],
  [(2,104)],
  [(1,105), (2,106), (3,107), (11,108), (12,109), (17,110)],
  [(2,111)],
  [(1,112), (2,113), (3,114), (10,115)],
  [(2,116)],
  [(4,117)],
  [(2,118)],
  [(2,119)],
  [(1,120), (2,121), (3,122), (17,123)],
  [(2,124)],
  [],
  [(2,39)],
  [],
  [(2,88)],
  [(2,98)],
  [(2,99)],
  [(7,100), (8,101), (13,102)],
  [(2,103)],
  [(2,104)],
  [(1,105), (2,106), (3,107), (11,108), (12,109), (17,110)],
  [(2,111)],
  [(1,112), (2,113), (3,114), (10,115)],
  [(2,116)],
  [(4,117)],
  [(2,118)],
  [(2,119)],
  [(1,120), (2,121), (3,122), (17,123)],
  [(2,124)],
  [],
  [(2,39)],
  [],
  [(2,88)],
  [(2,98)],
  [(2,99)],
  [(7,100), (8,101), (13,102)],
  [(2,103)],
  [(2,104)],
  [(1,105), (2,106), (3,107), (11,108), (12,109), (17,110)],
  [(2,111)],
  [(1,112), (2,113), (3,114), (10,115)],
  [(2,116)],
  [(4,117)],
  [(2,118)],
  [(2,119)],
  [(1,120), (2,121), (3,122), (17,123)],
  [(2,124)],
  []
]
def finalsData : Array Bool := #[false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]
def goodData : List GState := [
  ⟨0,0,0,2,0⟩,
  ⟨1,0,1,5,2⟩,
  ⟨3,3,0,2,0⟩,
  ⟨5,0,1,8,2⟩,
  ⟨6,7,0,2,0⟩,
  ⟨7,3,1,5,2⟩,
  ⟨9,9,0,2,0⟩,
  ⟨13,3,1,8,2⟩,
  ⟨14,15,0,2,0⟩,
  ⟨15,9,1,5,2⟩,
  ⟨17,17,0,2,0⟩,
  ⟨23,3,1,11,2⟩,
  ⟨25,9,1,8,2⟩,
  ⟨26,27,0,2,0⟩,
  ⟨27,17,1,5,2⟩,
  ⟨29,29,0,2,0⟩,
  ⟨40,9,1,17,2⟩,
  ⟨40,17,1,17,2⟩,
  ⟨40,29,1,17,2⟩,
  ⟨40,36,1,17,2⟩,
  ⟨40,107,1,17,2⟩,
  ⟨40,114,1,17,2⟩,
  ⟨40,122,1,17,2⟩,
  ⟨40,132,1,17,2⟩,
  ⟨40,181,1,17,2⟩,
  ⟨40,188,1,17,2⟩,
  ⟨41,34,0,2,0⟩,
  ⟨41,112,0,2,0⟩,
  ⟨41,186,0,2,0⟩,
  ⟨42,19,1,5,2⟩,
  ⟨42,31,1,5,2⟩,
  ⟨42,109,1,5,2⟩,
  ⟨42,134,1,5,2⟩,
  ⟨42,183,1,5,2⟩,
  ⟨44,36,0,2,0⟩,
  ⟨44,114,0,2,0⟩,
  ⟨44,188,0,2,0⟩,
  ⟨48,19,1,8,2⟩,
  ⟨48,31,1,8,2⟩,
  ⟨48,109,1,8,2⟩,
  ⟨48,134,1,8,2⟩,
  ⟨48,183,1,8,2⟩,
  ⟨49,120,0,2,0⟩,
  ⟨50,36,1,5,2⟩,
  ⟨50,114,1,5,2⟩,
  ⟨50,188,1,5,2⟩,
  ⟨52,122,0,2,0⟩,
  ⟨64,19,1,11,2⟩,
  ⟨64,31,1,11,2⟩,
  ⟨64,109,1,11,2⟩,
  ⟨64,134,1,11,2⟩,
  ⟨64,183,1,11,2⟩,
  ⟨66,36,1,8,2⟩,
  ⟨66,114,1,8,2⟩,
  ⟨66,188,1,8,2⟩,
  ⟨67,130,0,2,0⟩,
  ⟨68,122,1,5,2⟩,
  ⟨70,132,0,2,0⟩,
  ⟨88,9,1,14,2⟩,
  ⟨88,17,1,14,2⟩,
  ⟨88,29,1,14,2⟩,
  ⟨88,36,1,14,2⟩,
  ⟨88,107,1,14,2⟩,
  ⟨88,114,1,14,2⟩,
  ⟨88,122,1,14,2⟩,
  ⟨88,132,1,14,2⟩,
  ⟨88,181,1,14,2⟩,
  ⟨88,188,1,14,2⟩,
  ⟨90,19,0,2,0⟩,
  ⟨90,31,0,2,0⟩,
  ⟨90,109,0,2,0⟩,
  ⟨90,134,0,2,0⟩,
  ⟨90,183,0,2,0⟩,
  ⟨99,9,1,11,2⟩,
  ⟨99,17,1,11,2⟩,
  ⟨99,29,1,11,2⟩,
  ⟨99,107,1,11,2⟩,
  ⟨99,122,1,11,2⟩,
  ⟨99,132,1,11,2⟩,
  ⟨99,181,1,11,2⟩,
  ⟨103,17,1,8,2⟩,
  ⟨103,29,1,8,2⟩,
  ⟨103,107,1,8,2⟩,
  ⟨103,132,1,8,2⟩,
  ⟨103,181,1,8,2⟩,
  ⟨104,105,0,2,0⟩,
  ⟨105,29,1,5,2⟩,
  ⟨105,107,1,5,2⟩,
  ⟨105,181,1,5,2⟩,
  ⟨107,107,0,2,0⟩,
  ⟨139,36,1,11,2⟩,
  ⟨139,114,1,11,2⟩,
  ⟨139,188,1,11,2⟩,
  ⟨141,122,1,8,2⟩,
  ⟨142,179,0,2,0⟩,
  ⟨143,132,1,5,2⟩,
  ⟨145,181,0,2,0⟩
]
def subData : List (Nat × Nat) := [
  (4,12),
  (10,24),
  (11,22),
  (12,87),
  (18,100),
  (19,101),
  (20,102),
  (21,92),
  (22,39),
  (24,88),
  (30,100),
  (31,101),
  (32,102),
  (33,93),
  (34,94),
  (35,95),
  (36,96),
  (37,97),
  (38,98),
  (39,21),
  (39,39),
  (39,124),
  (40,40),
  (41,41),
  (42,42),
  (43,43),
  (44,44),
  (45,45),
  (45,127),
  (46,46),
  (46,125),
  (47,47),
  (47,173),
  (48,48),
  (49,49),
  (50,50),
  (51,51),
  (52,52),
  (53,53),
  (53,176),
  (54,54),
  (54,174),
  (55,47),
  (55,55),
  (56,48),
  (56,56),
  (57,49),
  (57,57),
  (58,50),
  (58,58),
  (59,51),
  (59,59),
  (60,52),
  (60,60),
  (61,53),
  (61,61),
  (62,54),
  (62,62),
  (63,39),
  (63,63),
  (64,64),
  (65,65),
  (65,88),
  (66,66),
  (67,67),
  (68,68),
  (69,69),
  (70,70),
  (71,71),
  (71,100),
  (72,72),
  (72,101),
  (73,73),
  (73,102),
  (74,74),
  (74,98),
  (75,63),
  (75,75),
  (76,64),
  (76,76),
  (77,65),
  (77,77),
  (78,66),
  (78,78),
  (79,67),
  (79,79),
  (80,68),
  (80,80),
  (81,69),
  (81,81),
  (82,70),
  (82,82),
  (83,71),
  (83,83),
  (84,72),
  (84,84),
  (85,73),
  (85,85),
  (86,74),
  (86,86),
  (87,10),
  (88,88),
  (89,89),
  (90,90),
  (91,91),
  (91,117),
  (92,40),
  (93,41),
  (93,93),
  (94,42),
  (94,94),
  (95,43),
  (95,95),
  (96,44),
  (96,96),
  (97,45),
  (97,97),
  (98,46),
  (98,98),
  (99,99),
  (100,89),
  (100,100),
  (101,90),
  (101,101),
  (102,91),
  (102,102),
  (103,103),
  (104,104),
  (105,105),
  (106,106),
  (107,107),
  (108,100),
  (108,108),
  (109,101),
  (109,109),
  (110,102),
  (110,110),
  (111,93),
  (111,111),
  (112,94),
  (112,112),
  (113,95),
  (113,113),
  (114,96),
  (114,114),
  (115,97),
  (115,115),
  (116,98),
  (116,116),
  (117,55),
  (117,117),
  (118,56),
  (118,118),
  (119,57),
  (119,119),
  (120,58),
  (120,120),
  (121,59),
  (121,121),
  (122,60),
  (122,122),
  (123,61),
  (123,123),
  (124,62),
  (124,124),
  (125,75),
  (125,125),
  (126,76),
  (126,126),
  (127,77),
  (127,127),
  (128,78),
  (128,128),
  (129,79),
  (129,129),
  (130,80),
  (130,130),
  (131,81),
  (131,131),
  (132,82),
  (132,132),
  (133,83),
  (133,133),
  (134,84),
  (134,134),
  (135,85),
  (135,135),
  (136,86),
  (136,136),
  (137,37),
  (137,115),
  (137,137),
  (137,189),
  (138,40),
  (138,138),
  (139,139),
  (140,91),
  (140,140),
  (141,141),
  (142,142),
  (143,143),
  (144,144),
  (145,145),
  (146,100),
  (146,146),
  (147,101),
  (147,147),
  (148,102),
  (148,148),
  (149,93),
  (149,149),
  (150,94),
  (150,150),
  (151,95),
  (151,151),
  (152,96),
  (152,152),
  (153,97),
  (153,153),
  (154,98),
  (154,154),
  (155,137),
  (155,155),
  (156,138),
  (156,156),
  (157,139),
  (157,157),
  (158,140),
  (158,158),
  (159,141),
  (159,159),
  (160,142),
  (160,160),
  (161,143),
  (161,161),
  (162,144),
  (162,162),
  (163,145),
  (163,163),
  (164,146),
  (164,164),
  (165,147),
  (165,165),
  (166,148),
  (166,166),
  (167,149),
  (167,167),
  (168,150),
  (168,168),
  (169,151),
  (169,169),
  (170,152),
  (170,170),
  (171,153),
  (171,171),
  (172,154),
  (172,172),
  (173,155),
  (173,173),
  (174,156),
  (174,174),
  (175,157),
  (175,175),
  (176,158),
  (176,176),
  (177,159),
  (177,177),
  (178,160),
  (178,178),
  (179,161),
  (179,179),
  (180,162),
  (180,180),
  (181,163),
  (181,181),
  (182,164),
  (182,182),
  (183,165),
  (183,183),
  (184,166),
  (184,184),
  (185,167),
  (185,185),
  (186,168),
  (186,186),
  (187,169),
  (187,187),
  (188,170),
  (188,188),
  (189,171),
  (189,189),
  (190,172),
  (190,190)
]

def dfa : DFA := ⟨fun i => (edgesData[i]?).getD [], fun i => (finalsData[i]?).getD false⟩

theorem good_checked : goodData.all (goodCheck dfa goodData subData) = true := by decide
theorem sub_checked : subData.all (subCheck dfa subData) = true := by decide
theorem start_good : (⟨0,0,0,2,0⟩ : GState) ∈ goodData := by decide
theorem seed_accept : accept dfa 0 [1,2] = true := by decide

theorem eff_zero (w : List Nat) : eff 0 w = enc w := by cases w <;> simp [eff,enc]

theorem return_closed (w : List Nat) (ha : accept dfa 0 w = true) :
    ∃ v n, 0<n ∧ accept dfa 0 v = true ∧
      run0 table n (frame [true] 0 w) = some (frame [true] 0 v) := by
  obtain ⟨v,hv,hacc⟩ := good_sound dfa goodData subData
    (List.all_eq_true.mp good_checked) (List.all_eq_true.mp sub_checked)
    w 0 0 0 2 0 start_good ha (by cases w <;> simp [guardOK])
  obtain ⟨n,R,hn,hr,henc⟩ := scan_sound w 0 2 v [true] hv
  have hf : frame [true] 0 v = A [true] (false::R) := by
    simp only [frame,eff_zero,henc,zeros]
    rfl
  exact ⟨v,n+3,by omega,hacc,by rw [hf]; exact join0 hr (reset R)⟩

open BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6Coverage.Agent50Zipper

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t w, k ≤ t ∧ accept dfa 0 w = true ∧
      run0 table t ⟨0,[],[]⟩ = some (frame [true] 0 w) := by
    intro k
    induction k with
    | zero => exact ⟨11,[1,2],by decide,seed_accept,seed⟩
    | succ k ih =>
      obtain ⟨t,w,ht,ha,hr⟩ := ih
      obtain ⟨v,n,hn,hv,hstep⟩ := return_closed w ha
      exact ⟨t+n,v,by omega,hv,join0 hr hstep⟩
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (frame [true] 0 w) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n blank with
    | none =>
      rw [he] at H
      contradiction
    | some c => rfl

#print axioms scan_sound
#print axioms good_sound
#print axioms good_checked
#print axioms sub_checked
#print axioms return_closed
#print axioms never

end BB6.Agent25Raw55X0LE721
