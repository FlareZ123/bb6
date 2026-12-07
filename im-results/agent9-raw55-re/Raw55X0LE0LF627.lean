import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE627
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def A (L R : List Bool) : Z0 := ⟨0,false::false::L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def term : List Bool := [true,false,true,false,false,true]
def chunk (p : Nat) (cut : Bool) : List Bool :=
  if p=0 then (if cut then [] else [false])
  else true::List.replicate (p+1+(if cut then 0 else 1)) false
def cutL (L : List Bool) (cut : Bool) : List Bool :=
  if cut then L else true::L

def go (p : Nat) (w : List Bool) : Option (List Bool) :=
  match w with
  | [] => some (chunk p true ++ term)
  | [false] => some (chunk p true ++ term)
  | [false,false] => some (chunk p true ++ term)
  | true::r => (go 0 r).map (fun v => chunk p false ++ v)
  | [false,true] => some (chunk p true ++ chunk 1 true ++ term)
  | false::true::false::r => (go 1 r).map (fun v => chunk p true ++ v)
  | false::true::true::_ => none
  | [false,false,true] => some (chunk p true ++ chunk 2 true ++ term)
  | false::false::true::false::r => (go 2 r).map (fun v => chunk p true ++ v)
  | false::false::true::true::r => (go 0 (false::false::r)).map
      (fun v => chunk p false ++ false::v)
  | false::false::false::r => some (chunk p true ++ term ++ r)
termination_by w.length
decreasing_by all_goals simp_wf <;> omega

theorem u_forward (L R : List Bool) :
    run0 table 7 (A L (true::R)) = some (A (true::L) R) := by rfl
theorem v_forward (L R : List Bool) :
    run0 table 3 (A L (false::true::false::R)) =
      some (A (true::true::false::L) R) := by rfl
theorem w_forward (L R : List Bool) :
    run0 table 8 (A L (false::false::true::false::R)) =
      some (A (true::true::true::false::L) R) := by rfl
theorem uu_forward (L R : List Bool) :
    run0 table 20 (A L (false::false::true::true::R)) =
      some (A (true::true::L) (false::false::R)) := by rfl
theorem u_reverse (L R : List Bool) (b : Bool) :
    run0 table (if b then 0 else 1) (E (cutL (true::L) b) R) =
      some (E (true::L) (chunk 0 b ++ R)) := by cases b <;> rfl
theorem v_reverse (L R : List Bool) (b : Bool) :
    run0 table (if b then 3 else 4) (E (cutL (true::false::true::L) b) R) =
      some (E L (chunk 1 b ++ R)) := by cases b <;> rfl
theorem w_reverse (L R : List Bool) (b : Bool) :
    run0 table (if b then 4 else 5) (E (cutL (true::true::false::true::L) b) R) =
      some (E L (chunk 2 b ++ R)) := by cases b <;> rfl
theorem uu_reverse (L R : List Bool) (b : Bool) :
    run0 table (if b then 1 else 2) (E (cutL (true::true::L) b) R) =
      some (E (true::L) (false::(chunk 0 b ++ R))) := by cases b <;> rfl

theorem term_full (L R : List Bool) :
    run0 table 11 (A (true::L) (false::false::false::R)) =
      some (E L (term++R)) := by rfl
theorem term_nil (L : List Bool) :
    run0 table 11 (A (true::L) []) = some (E L term) := by rfl
theorem term_one (L : List Bool) :
    run0 table 11 (A (true::L) [false]) = some (E L term) := by rfl
theorem term_two (L : List Bool) :
    run0 table 11 (A (true::L) [false,false]) = some (E L term) := by rfl
theorem v_end (L : List Bool) :
    run0 table 17 (A (true::L) [false,true]) =
      some (E L (chunk 1 true++term)) := by rfl
theorem w_end (L : List Bool) :
    run0 table 23 (A (true::L) [false,false,true]) =
      some (E L (chunk 2 true++term)) := by rfl
theorem reset (R : List Bool) (b : Bool) :
    run0 table (if b then 4 else 5) (E (cutL [] b) R) =
      some (A [true] (chunk 0 b ++ R)) := by cases b <;> rfl

theorem scan_sound (w : List Bool) (p : Nat) (v L : List Bool)
    (h : go p w = some v) :
    ∃ n b R, 0<n ∧ run0 table n (A (true::L) w) = some (E (cutL L b) R) ∧
      v = chunk p b ++ R := by
  generalize hlen : w.length = len
  induction len using Nat.strongRecOn generalizing w p v L with
  | ind len ih =>
    cases w with
    | nil =>
      rw [go.eq_def] at h
      have hv := (Option.some.inj h).symm
      exact ⟨11,true,term,by decide,term_nil L,hv⟩
    | cons a r =>
      cases a with
      | true =>
        rw [go.eq_def] at h
        cases hs : go 0 r with
        | none => simp [hs] at h
        | some u =>
          have hv : v=chunk p false++u := by simpa [hs] using h.symm
          obtain ⟨n,b,R,hn,hr,hu⟩ := ih r.length (by simp at hlen; omega) r 0 u (true::L) hs rfl
          exact ⟨7+n+(if b then 0 else 1),false,chunk 0 b++R,by omega,
            join0 (join0 (u_forward (true::L) r) hr) (u_reverse L R b),by rw [hv,hu]⟩
      | false =>
        cases r with
        | nil =>
          rw [go.eq_def] at h
          exact ⟨11,true,term,by decide,term_one L,(Option.some.inj h).symm⟩
        | cons a r =>
          cases a with
          | true =>
            cases r with
            | nil =>
              rw [go.eq_def] at h
              exact ⟨17,true,chunk 1 true++term,by decide,v_end L,
                by simpa only [List.append_assoc] using (Option.some.inj h).symm⟩
            | cons a r =>
              cases a with
              | true => rw [go.eq_def] at h; contradiction
              | false =>
                rw [go.eq_def] at h
                cases hs : go 1 r with
                | none => simp [hs] at h
                | some u =>
                  have hv : v=chunk p true++u := by simpa [hs] using h.symm
                  obtain ⟨n,b,R,hn,hr,hu⟩ := ih r.length (by simp at hlen; omega) r 1 u (true::false::true::L) hs rfl
                  exact ⟨3+n+(if b then 3 else 4),true,chunk 1 b++R,by omega,
                    join0 (join0 (v_forward (true::L) r) hr) (v_reverse L R b),by rw [hv,hu]⟩
          | false =>
            cases r with
            | nil =>
              rw [go.eq_def] at h
              exact ⟨11,true,term,by decide,term_two L,(Option.some.inj h).symm⟩
            | cons a r =>
              cases a with
              | false =>
                rw [go.eq_def] at h
                exact ⟨11,true,term++r,by decide,term_full L r,
                  by simpa only [List.append_assoc] using (Option.some.inj h).symm⟩
              | true =>
                cases r with
                | nil =>
                  rw [go.eq_def] at h
                  exact ⟨23,true,chunk 2 true++term,by decide,w_end L,
                    by simpa only [List.append_assoc] using (Option.some.inj h).symm⟩
                | cons a r =>
                  cases a with
                  | false =>
                    rw [go.eq_def] at h
                    cases hs : go 2 r with
                    | none => simp [hs] at h
                    | some u =>
                      have hv : v=chunk p true++u := by simpa [hs] using h.symm
                      obtain ⟨n,b,R,hn,hr,hu⟩ := ih r.length (by simp at hlen; omega) r 2 u (true::true::false::true::L) hs rfl
                      exact ⟨8+n+(if b then 4 else 5),true,chunk 2 b++R,by omega,
                        join0 (join0 (w_forward (true::L) r) hr) (w_reverse L R b),by rw [hv,hu]⟩
                  | true =>
                    rw [go.eq_def] at h
                    cases hs : go 0 (false::false::r) with
                    | none => simp [hs] at h
                    | some u =>
                      have hv : v=chunk p false++false::u := by simpa [hs] using h.symm
                      obtain ⟨n,b,R,hn,hr,hu⟩ := ih (false::false::r).length
                        (by simp at hlen ⊢; omega) (false::false::r) 0 u (true::true::L) hs rfl
                      exact ⟨20+n+(if b then 1 else 2),false,false::(chunk 0 b++R),by omega,
                        join0 (join0 (uu_forward (true::L) r) hr) (uu_reverse L R b),by rw [hv,hu]⟩

theorem seed : run0 table 13 ⟨0,[],[]⟩ = some (A [true] [true,false,false,true]) := by rfl

#print axioms scan_sound


structure DFA where
  next : Nat → Bool → Option Nat
  final : Nat → Bool

structure IState where
  i : Nat
  pad : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def inNext (d : DFA) (s : IState) (b : Bool) : Option IState :=
  match s.pad with
  | 0 => (d.next s.i b).map (fun i => ⟨i,0⟩)
  | k+1 => if b then none else some ⟨s.i,k⟩
def inFinal (d : DFA) (s : IState) : Bool := s.pad==0 && d.final s.i
def pad2 (s : IState) : IState := ⟨s.i,s.pad+2⟩

def walk {α : Type} (next : α → Bool → Option α) (s : α) : List Bool → Option α
  | [] => some s
  | b::r => (next s b).bind (fun j => walk next j r)
def accept {α : Type} (next : α → Bool → Option α) (final : α → Bool) (s : α) (w : List Bool) : Bool :=
  (walk next s w).elim false final
abbrev accI (d : DFA) := accept (inNext d) (inFinal d)
abbrev accO (d : DFA) := accept d.next d.final

theorem walk_append {α : Type} (next : α → Bool → Option α) (s : α) (u v : List Bool) :
    walk next s (u++v) = (walk next s u).bind (fun j => walk next j v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a r ih =>
    simp only [List.cons_append,walk]
    cases h : next s a with
    | none => rfl
    | some j => exact ih j

theorem accept_prepend {α : Type} (next : α → Bool → Option α) (final : α → Bool)
    (s j : α) (u v : List Bool) (hu : walk next s u = some j)
    (hv : accept next final j v = true) :
    accept next final s (u++v) = true := by
  unfold accept
  rw [walk_append,hu]
  exact hv

theorem accept_split {α : Type} (next : α → Bool → Option α) (final : α → Bool)
    (s : α) (u v : List Bool) (h : accept next final s (u++v) = true) :
    ∃ j, walk next s u = some j ∧ accept next final j v = true := by
  cases hwalk : walk next s u with
  | none => simp [accept,walk_append,hwalk] at h
  | some j =>
    exact ⟨j,rfl,by simpa [accept,walk_append,hwalk] using h⟩

theorem pad_accept (d : DFA) (s : IState) (w : List Bool) :
    accI d (pad2 s) (false::false::w) = accI d s w := by cases s; rfl

structure SState where
  i : IState
  o : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr
structure GState where
  i : IState
  o : Nat
  p : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def subEdge (d : DFA) (S : List SState) (s : SState) (b : Bool) : Bool :=
  match inNext d s.i b with
  | none => true
  | some i =>
    match d.next s.o b with
    | none => false
    | some o => S.contains ⟨i,o⟩
def subCheck (d : DFA) (S : List SState) (s : SState) : Bool :=
  (!inFinal d s.i || d.final s.o) &&
    ([false,true].all (subEdge d S s))

theorem sub_sound (d : DFA) (S : List SState)
    (hS : ∀ s ∈ S, subCheck d S s = true)
    (w : List Bool) (i : IState) (o : Nat) (hm : (⟨i,o⟩ : SState) ∈ S)
    (ha : accI d i w = true) : accO d o w = true := by
  induction w generalizing i o with
  | nil =>
    have hc := (Bool.and_eq_true_iff.mp (hS _ hm)).1
    have hi : inFinal d i = true := ha
    change d.final o = true
    simpa [hi] using hc
  | cons b r ih =>
    have hc := (Bool.and_eq_true_iff.mp (hS _ hm)).2
    have he := List.all_eq_true.mp hc b (by cases b <;> simp)
    obtain ⟨j,hj,hja⟩ := accept_split (inNext d) (inFinal d) i [b] r ha
    have hj' : inNext d i b = some j := by simpa [walk] using hj
    cases ho : d.next o b with
    | none => simp [subEdge,hj',ho] at he
    | some k =>
      have hs : (⟨j,k⟩ : SState) ∈ S := List.contains_iff_mem.mp (by simpa [subEdge,hj',ho] using he)
      exact accept_prepend d.next d.final o k [b] r (by simp [walk,ho]) (ih j k hs hja)

def outSub (d : DFA) (S : List SState) (i : IState) (o : Nat) (pre : List Bool) : Bool :=
  match walk d.next o pre with
  | none => false
  | some j => S.contains ⟨i,j⟩

def outGood (d : DFA) (C : List GState) (i : IState) (o p : Nat) (pre : List Bool) : Bool :=
  match walk d.next o pre with
  | none => false
  | some j => C.contains ⟨i,j,p⟩

theorem outSub_sound (d : DFA) (S : List SState)
    (hS : ∀ s ∈ S, subCheck d S s = true)
    (i : IState) (o : Nat) (pre w : List Bool) (hc : outSub d S i o pre = true)
    (ha : accI d i w = true) : accO d o (pre++w) = true := by
  cases h : walk d.next o pre with
  | none => simp [outSub,h] at hc
  | some j =>
    have hm : (⟨i,j⟩ : SState) ∈ S := List.contains_iff_mem.mp (by simpa [outSub,h] using hc)
    exact accept_prepend d.next d.final o j pre w h (sub_sound d S hS w i j hm ha)

theorem outGood_mem (d : DFA) (C : List GState) (i : IState) (o p : Nat)
    (pre : List Bool) (h : outGood d C i o p pre = true) :
    ∃ j, walk d.next o pre = some j ∧ (⟨i,j,p⟩ : GState) ∈ C := by
  cases ho : walk d.next o pre with
  | none => simp [outGood,ho] at h
  | some j => exact ⟨j,rfl,List.contains_iff_mem.mp (by simpa [outGood,ho] using h)⟩

structure Rule where
  pre : List Bool
  kind : Nat
  short : Bool
  deriving DecidableEq

def rules : List Rule := [
  ⟨[true],0,false⟩,
  ⟨[false,true,false],1,false⟩,
  ⟨[false,false,true,false],2,false⟩,
  ⟨[false,false,true,true],4,false⟩,
  ⟨[false,false,false],3,false⟩,
  ⟨[false,true,true],5,false⟩,
  ⟨[],3,true⟩,
  ⟨[false],3,true⟩,
  ⟨[false,false],3,true⟩,
  ⟨[false,true],1,true⟩,
  ⟨[false,false,true],2,true⟩]

def checkAct (d : DFA) (C : List GState) (S : List SState)
    (s : GState) (i : IState) (r : Rule) : Bool :=
  if r.short then
    if r.kind==3 then accO d s.o (chunk s.p true ++ term)
    else accO d s.o (chunk s.p true ++ chunk r.kind true ++ term)
  else
    match r.kind with
    | 0 => outGood d C i s.o 0 (chunk s.p false)
    | 1 => outGood d C i s.o 1 (chunk s.p true)
    | 2 => outGood d C i s.o 2 (chunk s.p true)
    | 3 => outSub d S i s.o (chunk s.p true ++ term)
    | 4 => outGood d C (pad2 i) s.o 0 (chunk s.p false ++ [false])
    | _ => false

def ruleCheck (d : DFA) (C : List GState) (S : List SState)
    (s : GState) (r : Rule) : Bool :=
  match walk (inNext d) s.i r.pre with
  | none => true
  | some i => if r.short && !inFinal d i then true else checkAct d C S s i r

def goodCheck (d : DFA) (C : List GState) (S : List SState) (s : GState) : Bool :=
  rules.all (ruleCheck d C S s)

theorem rule_checked (d : DFA) (C : List GState) (S : List SState)
    (hC : ∀ s ∈ C, goodCheck d C S s = true)
    (s : GState) (hm : s ∈ C) (r : Rule) (hr : r ∈ rules) (w : List Bool)
    (ha : accI d s.i (r.pre++w) = true)
    (hs : r.short = true → w = []) :
    ∃ i, accI d i w = true ∧ checkAct d C S s i r = true := by
  have hc := List.all_eq_true.mp (hC s hm) r hr
  obtain ⟨i,hi,hia⟩ := accept_split (inNext d) (inFinal d) s.i r.pre w ha
  have hh : (r.short && !inFinal d i) = false := by
    cases he : r.short with
    | false => rfl
    | true =>
      have hw := hs he
      subst w
      have hf : inFinal d i = true := hia
      simp [hf]
  exact ⟨i,hia,by simpa [ruleCheck,hi,hh] using hc⟩

theorem good_sound (d : DFA) (C : List GState) (S : List SState)
    (hC : ∀ s ∈ C, goodCheck d C S s = true)
    (hS : ∀ s ∈ S, subCheck d S s = true)
    (w : List Bool) (i : IState) (o p : Nat)
    (hm : (⟨i,o,p⟩ : GState) ∈ C)
    (ha : accI d i w = true) :
    ∃ v, go p w = some v ∧ accO d o v = true := by
  generalize hlen : w.length = len
  induction len using Nat.strongRecOn generalizing w i o p with
  | ind len ih =>
    cases w with
    | nil =>
      obtain ⟨j,_,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
        ⟨[],3,true⟩ (by decide) [] ha (by intro; rfl)
      have hc : accO d o (chunk p true ++ term) = true := hk
      exact ⟨chunk p true ++ term,by rw [go.eq_def],hc⟩
    | cons b r =>
      cases b with
      | true =>
        obtain ⟨j,hja,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
          ⟨[true],0,false⟩ (by decide) r ha (by intro h; contradiction)
        have hc : outGood d C j o 0 (chunk p false) = true := hk
        obtain ⟨o',hw,hm'⟩ := outGood_mem d C j o 0 (chunk p false) hc
        obtain ⟨v,hv,hacc⟩ := ih r.length (by simp at hlen ⊢; omega) r j o' 0 hm' hja rfl
        refine ⟨(chunk p false)++v,?_,accept_prepend d.next d.final o o' (chunk p false) v hw hacc⟩
        rw [go.eq_def]
        simp only [hv,Option.map_some,List.append_assoc,List.singleton_append]
      | false =>
        cases r with
        | nil =>
          obtain ⟨j,_,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
            ⟨[false],3,true⟩ (by decide) [] ha (by intro; rfl)
          have hc : accO d o (chunk p true ++ term) = true := hk
          exact ⟨chunk p true ++ term,by rw [go.eq_def],hc⟩
        | cons b r =>
          cases b with
          | true =>
            cases r with
            | nil =>
              obtain ⟨j,_,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                ⟨[false,true],1,true⟩ (by decide) [] ha (by intro; rfl)
              have hc : accO d o (chunk p true ++ chunk 1 true ++ term) = true := hk
              exact ⟨chunk p true ++ chunk 1 true ++ term,by rw [go.eq_def],hc⟩
            | cons b r =>
              cases b with
              | true =>
                obtain ⟨j,_,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                  ⟨[false,true,true],5,false⟩ (by decide) r ha (by intro h; contradiction)
                contradiction
              | false =>
                obtain ⟨j,hja,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                  ⟨[false,true,false],1,false⟩ (by decide) r ha (by intro h; contradiction)
                have hc : outGood d C j o 1 (chunk p true) = true := hk
                obtain ⟨o',hw,hm'⟩ := outGood_mem d C j o 1 (chunk p true) hc
                obtain ⟨v,hv,hacc⟩ := ih r.length (by simp at hlen ⊢; omega) r j o' 1 hm' hja rfl
                refine ⟨(chunk p true)++v,?_,accept_prepend d.next d.final o o' (chunk p true) v hw hacc⟩
                rw [go.eq_def]
                simp only [hv,Option.map_some,List.append_assoc,List.singleton_append]
          | false =>
            cases r with
            | nil =>
              obtain ⟨j,_,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                ⟨[false,false],3,true⟩ (by decide) [] ha (by intro; rfl)
              have hc : accO d o (chunk p true ++ term) = true := hk
              exact ⟨chunk p true ++ term,by rw [go.eq_def],hc⟩
            | cons b r =>
              cases b with
              | false =>
                obtain ⟨j,hja,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                  ⟨[false,false,false],3,false⟩ (by decide) r ha (by intro h; contradiction)
                have hc : outSub d S j o (chunk p true ++ term) = true := hk
                exact ⟨chunk p true ++ term ++ r,by rw [go.eq_def],by
                  simpa only [List.append_assoc] using outSub_sound d S hS j o (chunk p true ++ term) r hc hja⟩
              | true =>
                cases r with
                | nil =>
                  obtain ⟨j,_,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                    ⟨[false,false,true],2,true⟩ (by decide) [] ha (by intro; rfl)
                  have hc : accO d o (chunk p true ++ chunk 2 true ++ term) = true := hk
                  exact ⟨chunk p true ++ chunk 2 true ++ term,by rw [go.eq_def],hc⟩
                | cons b r =>
                  cases b with
                  | false =>
                    obtain ⟨j,hja,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                      ⟨[false,false,true,false],2,false⟩ (by decide) r ha (by intro h; contradiction)
                    have hc : outGood d C j o 2 (chunk p true) = true := hk
                    obtain ⟨o',hw,hm'⟩ := outGood_mem d C j o 2 (chunk p true) hc
                    obtain ⟨v,hv,hacc⟩ := ih r.length (by simp at hlen ⊢; omega) r j o' 2 hm' hja rfl
                    refine ⟨(chunk p true)++v,?_,accept_prepend d.next d.final o o' (chunk p true) v hw hacc⟩
                    rw [go.eq_def]
                    simp only [hv,Option.map_some,List.append_assoc,List.singleton_append]
                  | true =>
                    obtain ⟨j,hja,hk⟩ := rule_checked d C S hC ⟨i,o,p⟩ hm
                      ⟨[false,false,true,true],4,false⟩ (by decide) r ha (by intro h; contradiction)
                    have hc : outGood d C (pad2 j) o 0 (chunk p false ++ [false]) = true := hk
                    obtain ⟨o',hw,hm'⟩ := outGood_mem d C (pad2 j) o 0 (chunk p false ++ [false]) hc
                    have hja' : accI d (pad2 j) (false::false::r) = true := by rw [pad_accept]; exact hja
                    obtain ⟨v,hv,hacc⟩ := ih (false::false::r).length (by simp at hlen ⊢; omega) (false::false::r) (pad2 j) o' 0 hm' hja' rfl
                    refine ⟨(chunk p false ++ [false])++v,?_,accept_prepend d.next d.final o o' (chunk p false ++ [false]) v hw hacc⟩
                    rw [go.eq_def]
                    simp only [hv,Option.map_some,List.append_assoc,List.singleton_append]

def nextData : Array (Option Nat × Option Nat) := #[
  (some 1, some 2),
  (none, some 5),
  (some 3, none),
  (some 4, none),
  (none, some 9),
  (some 6, none),
  (some 7, none),
  (some 8, none),
  (none, some 16),
  (some 10, none),
  (some 11, none),
  (some 12, none),
  (some 13, none),
  (some 14, some 18),
  (some 15, none),
  (none, some 22),
  (some 17, none),
  (none, some 24),
  (some 19, none),
  (some 20, none),
  (some 21, none),
  (none, some 41),
  (some 23, none),
  (none, some 46),
  (some 25, none),
  (some 26, none),
  (none, some 98),
  (some 28, none),
  (some 29, some 95),
  (some 30, some 27),
  (some 31, some 53),
  (some 32, some 58),
  (some 15, some 39),
  (some 34, none),
  (some 35, none),
  (some 36, some 66),
  (some 37, some 53),
  (some 38, some 68),
  (none, some 39),
  (some 40, none),
  (none, some 72),
  (some 42, none),
  (some 43, some 101),
  (some 44, none),
  (some 45, some 119),
  (some 38, none),
  (some 47, none),
  (some 48, none),
  (none, some 124),
  (some 38, none),
  (some 51, none),
  (some 52, none),
  (none, some 128),
  (some 54, none),
  (some 55, some 63),
  (some 56, some 66),
  (some 57, some 53),
  (some 32, some 68),
  (some 59, none),
  (some 60, none),
  (some 61, none),
  (some 62, some 41),
  (none, some 92),
  (some 64, none),
  (some 65, none),
  (none, some 117),
  (some 67, none),
  (some 29, some 50),
  (some 69, none),
  (some 70, none),
  (some 71, some 86),
  (some 62, some 89),
  (some 73, none),
  (some 74, none),
  (none, some 104),
  (some 76, none),
  (some 77, none),
  (some 78, some 27),
  (some 45, some 33),
  (some 80, none),
  (some 81, some 95),
  (some 82, some 27),
  (some 45, some 53),
  (some 84, none),
  (some 85, none),
  (none, some 66),
  (some 87, none),
  (some 88, none),
  (none, some 75),
  (some 90, none),
  (some 91, some 101),
  (some 82, some 66),
  (some 93, none),
  (some 94, none),
  (none, some 86),
  (some 96, none),
  (some 97, none),
  (none, some 113),
  (some 99, some 68),
  (some 100, none),
  (none, some 126),
  (some 102, none),
  (some 103, none),
  (none, some 49),
  (some 105, none),
  (some 106, none),
  (some 107, some 79),
  (none, some 83),
  (some 109, none),
  (some 110, none),
  (some 71, none),
  (some 112, none),
  (some 88, some 72),
  (some 114, some 108),
  (some 115, some 111),
  (some 116, some 27),
  (none, some 33),
  (some 118, some 68),
  (some 100, some 39),
  (some 120, none),
  (some 121, none),
  (some 122, none),
  (some 123, some 53),
  (none, some 68),
  (some 125, none),
  (some 106, some 86),
  (some 127, none),
  (none, some 95),
  (some 129, some 108),
  (some 130, some 111),
  (none, some 27)
]
def finalsData : Array Bool := #[false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false]
def dfa : DFA := ⟨fun i b => let e := (nextData[i]?).getD (none,none); if b then e.2 else e.1, fun i => (finalsData[i]?).getD false⟩
def goodData : List GState := [
  ⟨⟨0,0⟩,0,0⟩,
  ⟨⟨2,0⟩,1,0⟩,
  ⟨⟨6,0⟩,0,1⟩,
  ⟨⟨10,0⟩,1,2⟩,
  ⟨⟨17,0⟩,4,2⟩,
  ⟨⟨24,0⟩,13,0⟩,
  ⟨⟨28,0⟩,29,1⟩,
  ⟨⟨28,0⟩,35,1⟩,
  ⟨⟨28,0⟩,36,1⟩,
  ⟨⟨28,0⟩,55,1⟩,
  ⟨⟨28,0⟩,56,1⟩,
  ⟨⟨28,0⟩,71,1⟩,
  ⟨⟨28,0⟩,77,1⟩,
  ⟨⟨28,0⟩,91,1⟩,
  ⟨⟨28,0⟩,122,1⟩,
  ⟨⟨34,0⟩,36,2⟩,
  ⟨⟨34,0⟩,56,2⟩,
  ⟨⟨34,0⟩,71,2⟩,
  ⟨⟨34,0⟩,122,2⟩,
  ⟨⟨39,0⟩,62,0⟩,
  ⟨⟨50,0⟩,36,0⟩,
  ⟨⟨50,0⟩,56,0⟩,
  ⟨⟨54,0⟩,29,2⟩,
  ⟨⟨54,0⟩,30,2⟩,
  ⟨⟨54,0⟩,35,2⟩,
  ⟨⟨54,0⟩,55,2⟩,
  ⟨⟨54,0⟩,56,2⟩,
  ⟨⟨54,0⟩,77,2⟩,
  ⟨⟨54,0⟩,82,2⟩,
  ⟨⟨54,0⟩,91,2⟩,
  ⟨⟨63,0⟩,31,0⟩,
  ⟨⟨63,0⟩,57,0⟩,
  ⟨⟨67,0⟩,30,1⟩,
  ⟨⟨67,0⟩,56,1⟩,
  ⟨⟨67,0⟩,78,1⟩,
  ⟨⟨67,0⟩,82,1⟩,
  ⟨⟨68,2⟩,15,0⟩,
  ⟨⟨73,0⟩,37,1⟩,
  ⟨⟨73,0⟩,57,1⟩,
  ⟨⟨73,0⟩,62,1⟩,
  ⟨⟨73,0⟩,123,1⟩,
  ⟨⟨76,0⟩,37,2⟩,
  ⟨⟨76,0⟩,57,2⟩,
  ⟨⟨76,0⟩,123,2⟩,
  ⟨⟨80,0⟩,88,1⟩,
  ⟨⟨84,0⟩,88,2⟩,
  ⟨⟨95,0⟩,30,0⟩,
  ⟨⟨95,0⟩,44,0⟩,
  ⟨⟨95,0⟩,56,0⟩,
  ⟨⟨95,0⟩,78,0⟩,
  ⟨⟨95,0⟩,82,0⟩,
  ⟨⟨99,0⟩,13,2⟩,
  ⟨⟨105,0⟩,70,1⟩,
  ⟨⟨105,0⟩,94,1⟩,
  ⟨⟨108,2⟩,32,0⟩,
  ⟨⟨108,2⟩,38,0⟩,
  ⟨⟨111,0⟩,37,0⟩,
  ⟨⟨111,0⟩,57,0⟩,
  ⟨⟨111,0⟩,123,0⟩,
  ⟨⟨114,0⟩,30,2⟩,
  ⟨⟨114,0⟩,44,2⟩,
  ⟨⟨114,0⟩,56,2⟩,
  ⟨⟨114,0⟩,78,2⟩,
  ⟨⟨114,0⟩,82,2⟩,
  ⟨⟨118,0⟩,31,2⟩,
  ⟨⟨118,0⟩,57,2⟩,
  ⟨⟨127,0⟩,21,1⟩,
  ⟨⟨127,0⟩,61,1⟩,
  ⟨⟨127,0⟩,71,1⟩,
  ⟨⟨129,0⟩,36,2⟩,
  ⟨⟨129,0⟩,56,2⟩
]
def subData : List SState := [
  ⟨⟨13,0⟩,98⟩,
  ⟨⟨14,0⟩,99⟩,
  ⟨⟨15,0⟩,15⟩,
  ⟨⟨15,0⟩,100⟩,
  ⟨⟨15,0⟩,115⟩,
  ⟨⟨15,0⟩,130⟩,
  ⟨⟨18,0⟩,68⟩,
  ⟨⟨19,0⟩,69⟩,
  ⟨⟨20,0⟩,70⟩,
  ⟨⟨21,0⟩,71⟩,
  ⟨⟨22,0⟩,22⟩,
  ⟨⟨22,0⟩,27⟩,
  ⟨⟨22,0⟩,126⟩,
  ⟨⟨23,0⟩,23⟩,
  ⟨⟨23,0⟩,28⟩,
  ⟨⟨23,0⟩,127⟩,
  ⟨⟨27,0⟩,27⟩,
  ⟨⟨28,0⟩,28⟩,
  ⟨⟨29,0⟩,29⟩,
  ⟨⟨30,0⟩,30⟩,
  ⟨⟨31,0⟩,31⟩,
  ⟨⟨31,0⟩,113⟩,
  ⟨⟨31,0⟩,128⟩,
  ⟨⟨32,0⟩,32⟩,
  ⟨⟨32,0⟩,114⟩,
  ⟨⟨32,0⟩,118⟩,
  ⟨⟨32,0⟩,129⟩,
  ⟨⟨33,0⟩,33⟩,
  ⟨⟨33,0⟩,53⟩,
  ⟨⟨34,0⟩,34⟩,
  ⟨⟨34,0⟩,54⟩,
  ⟨⟨35,0⟩,35⟩,
  ⟨⟨35,0⟩,55⟩,
  ⟨⟨36,0⟩,36⟩,
  ⟨⟨36,0⟩,56⟩,
  ⟨⟨37,0⟩,37⟩,
  ⟨⟨37,0⟩,57⟩,
  ⟨⟨37,0⟩,117⟩,
  ⟨⟨38,0⟩,32⟩,
  ⟨⟨38,0⟩,38⟩,
  ⟨⟨38,0⟩,114⟩,
  ⟨⟨38,0⟩,118⟩,
  ⟨⟨39,0⟩,39⟩,
  ⟨⟨39,0⟩,111⟩,
  ⟨⟨40,0⟩,40⟩,
  ⟨⟨40,0⟩,112⟩,
  ⟨⟨41,0⟩,41⟩,
  ⟨⟨41,0⟩,89⟩,
  ⟨⟨42,0⟩,42⟩,
  ⟨⟨42,0⟩,90⟩,
  ⟨⟨43,0⟩,43⟩,
  ⟨⟨43,0⟩,91⟩,
  ⟨⟨44,0⟩,44⟩,
  ⟨⟨44,0⟩,82⟩,
  ⟨⟨45,0⟩,31⟩,
  ⟨⟨45,0⟩,45⟩,
  ⟨⟨45,0⟩,49⟩,
  ⟨⟨45,0⟩,113⟩,
  ⟨⟨46,0⟩,46⟩,
  ⟨⟨46,0⟩,95⟩,
  ⟨⟨47,0⟩,47⟩,
  ⟨⟨47,0⟩,96⟩,
  ⟨⟨48,0⟩,48⟩,
  ⟨⟨48,0⟩,97⟩,
  ⟨⟨49,0⟩,49⟩,
  ⟨⟨49,0⟩,113⟩,
  ⟨⟨50,0⟩,50⟩,
  ⟨⟨50,0⟩,95⟩,
  ⟨⟨51,0⟩,51⟩,
  ⟨⟨51,0⟩,96⟩,
  ⟨⟨52,0⟩,52⟩,
  ⟨⟨52,0⟩,97⟩,
  ⟨⟨53,0⟩,53⟩,
  ⟨⟨54,0⟩,54⟩,
  ⟨⟨55,0⟩,55⟩,
  ⟨⟨56,0⟩,56⟩,
  ⟨⟨57,0⟩,57⟩,
  ⟨⟨57,0⟩,117⟩,
  ⟨⟨58,0⟩,58⟩,
  ⟨⟨58,0⟩,108⟩,
  ⟨⟨59,0⟩,59⟩,
  ⟨⟨59,0⟩,109⟩,
  ⟨⟨60,0⟩,60⟩,
  ⟨⟨60,0⟩,110⟩,
  ⟨⟨61,0⟩,61⟩,
  ⟨⟨61,0⟩,71⟩,
  ⟨⟨62,0⟩,62⟩,
  ⟨⟨62,0⟩,107⟩,
  ⟨⟨63,0⟩,63⟩,
  ⟨⟨64,0⟩,64⟩,
  ⟨⟨65,0⟩,65⟩,
  ⟨⟨66,0⟩,27⟩,
  ⟨⟨66,0⟩,66⟩,
  ⟨⟨67,0⟩,28⟩,
  ⟨⟨67,0⟩,67⟩,
  ⟨⟨68,0⟩,68⟩,
  ⟨⟨69,0⟩,69⟩,
  ⟨⟨69,0⟩,124⟩,
  ⟨⟨70,0⟩,70⟩,
  ⟨⟨70,0⟩,125⟩,
  ⟨⟨71,0⟩,71⟩,
  ⟨⟨71,0⟩,106⟩,
  ⟨⟨72,0⟩,72⟩,
  ⟨⟨73,0⟩,73⟩,
  ⟨⟨74,0⟩,74⟩,
  ⟨⟨75,0⟩,27⟩,
  ⟨⟨75,0⟩,75⟩,
  ⟨⟨76,0⟩,28⟩,
  ⟨⟨76,0⟩,76⟩,
  ⟨⟨77,0⟩,29⟩,
  ⟨⟨77,0⟩,77⟩,
  ⟨⟨78,0⟩,30⟩,
  ⟨⟨78,0⟩,78⟩,
  ⟨⟨79,0⟩,27⟩,
  ⟨⟨79,0⟩,79⟩,
  ⟨⟨80,0⟩,28⟩,
  ⟨⟨80,0⟩,80⟩,
  ⟨⟨81,0⟩,29⟩,
  ⟨⟨81,0⟩,81⟩,
  ⟨⟨82,0⟩,30⟩,
  ⟨⟨82,0⟩,82⟩,
  ⟨⟨83,0⟩,33⟩,
  ⟨⟨83,0⟩,83⟩,
  ⟨⟨84,0⟩,34⟩,
  ⟨⟨84,0⟩,84⟩,
  ⟨⟨85,0⟩,35⟩,
  ⟨⟨85,0⟩,85⟩,
  ⟨⟨86,0⟩,66⟩,
  ⟨⟨86,0⟩,86⟩,
  ⟨⟨86,0⟩,111⟩,
  ⟨⟨87,0⟩,67⟩,
  ⟨⟨87,0⟩,87⟩,
  ⟨⟨87,0⟩,112⟩,
  ⟨⟨88,0⟩,29⟩,
  ⟨⟨88,0⟩,88⟩,
  ⟨⟨89,0⟩,79⟩,
  ⟨⟨89,0⟩,89⟩,
  ⟨⟨90,0⟩,80⟩,
  ⟨⟨90,0⟩,90⟩,
  ⟨⟨91,0⟩,81⟩,
  ⟨⟨91,0⟩,91⟩,
  ⟨⟨92,0⟩,83⟩,
  ⟨⟨92,0⟩,92⟩,
  ⟨⟨93,0⟩,84⟩,
  ⟨⟨93,0⟩,93⟩,
  ⟨⟨94,0⟩,85⟩,
  ⟨⟨94,0⟩,94⟩,
  ⟨⟨95,0⟩,95⟩,
  ⟨⟨96,0⟩,96⟩,
  ⟨⟨97,0⟩,97⟩,
  ⟨⟨100,0⟩,100⟩,
  ⟨⟨101,0⟩,95⟩,
  ⟨⟨101,0⟩,101⟩,
  ⟨⟨102,0⟩,96⟩,
  ⟨⟨102,0⟩,102⟩,
  ⟨⟨103,0⟩,97⟩,
  ⟨⟨103,0⟩,103⟩,
  ⟨⟨104,0⟩,104⟩,
  ⟨⟨105,0⟩,105⟩,
  ⟨⟨106,0⟩,106⟩,
  ⟨⟨106,0⟩,115⟩,
  ⟨⟨107,0⟩,107⟩,
  ⟨⟨107,0⟩,116⟩,
  ⟨⟨108,0⟩,108⟩,
  ⟨⟨109,0⟩,104⟩,
  ⟨⟨109,0⟩,109⟩,
  ⟨⟨110,0⟩,105⟩,
  ⟨⟨110,0⟩,110⟩,
  ⟨⟨111,0⟩,111⟩,
  ⟨⟨112,0⟩,112⟩,
  ⟨⟨113,0⟩,113⟩,
  ⟨⟨114,0⟩,114⟩,
  ⟨⟨115,0⟩,115⟩,
  ⟨⟨116,0⟩,116⟩,
  ⟨⟨117,0⟩,117⟩,
  ⟨⟨118,0⟩,118⟩,
  ⟨⟨119,0⟩,53⟩,
  ⟨⟨119,0⟩,119⟩,
  ⟨⟨120,0⟩,54⟩,
  ⟨⟨120,0⟩,120⟩,
  ⟨⟨121,0⟩,55⟩,
  ⟨⟨121,0⟩,121⟩,
  ⟨⟨122,0⟩,56⟩,
  ⟨⟨122,0⟩,122⟩,
  ⟨⟨123,0⟩,57⟩,
  ⟨⟨123,0⟩,123⟩,
  ⟨⟨124,0⟩,113⟩,
  ⟨⟨124,0⟩,124⟩,
  ⟨⟨125,0⟩,114⟩,
  ⟨⟨125,0⟩,125⟩,
  ⟨⟨126,0⟩,126⟩,
  ⟨⟨127,0⟩,127⟩,
  ⟨⟨128,0⟩,113⟩,
  ⟨⟨128,0⟩,128⟩,
  ⟨⟨129,0⟩,114⟩,
  ⟨⟨129,0⟩,129⟩,
  ⟨⟨130,0⟩,115⟩,
  ⟨⟨130,0⟩,130⟩
]

theorem good_checked : goodData.all (goodCheck dfa goodData subData) = true := by decide
theorem sub_checked : subData.all (subCheck dfa subData) = true := by decide
theorem start_good : (⟨⟨0,0⟩,0,0⟩ : GState) ∈ goodData := by decide
theorem seed_accept : accI dfa ⟨0,0⟩ [true,false,false,true] = true := by decide

theorem acc_zero (d : DFA) (i : Nat) (w : List Bool) :
    accI d ⟨i,0⟩ w = accO d i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b r ih =>
    cases h : d.next i b with
    | none => simp [accI,accO,accept,walk,inNext,h]
    | some j => simpa [accI,accO,accept,walk,inNext,h] using ih j

theorem return_closed (w : List Bool) (ha : accI dfa ⟨0,0⟩ w = true) :
    ∃ v n, 0<n ∧ accI dfa ⟨0,0⟩ v = true ∧
      run0 table n (A [true] w) = some (A [true] v) := by
  obtain ⟨v,hv,hacc⟩ := good_sound dfa goodData subData
    (List.all_eq_true.mp good_checked) (List.all_eq_true.mp sub_checked)
    w ⟨0,0⟩ 0 0 start_good ha
  obtain ⟨n,b,R,hn,hr,he⟩ := scan_sound w 0 v [] hv
  exact ⟨v,n+(if b then 4 else 5),by omega,(acc_zero dfa 0 v).trans hacc,by rw [he]; exact join0 hr (reset R b)⟩
open BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6Coverage.Agent50Zipper

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t w, k ≤ t ∧ accI dfa ⟨0,0⟩ w = true ∧
      run0 table t ⟨0,[],[]⟩ = some (A [true] w) := by
    intro k
    induction k with
    | zero => exact ⟨13,[true,false,false,true],by decide,seed_accept,seed⟩
    | succ k ih =>
      obtain ⟨t,w,ht,ha,hr⟩ := ih
      obtain ⟨v,n,hn,hv,hstep⟩ := return_closed w ha
      exact ⟨t+n,v,by omega,hv,join0 hr hstep⟩
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (A [true] w) :=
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

end BB6.Agent25Raw55X0LE627
