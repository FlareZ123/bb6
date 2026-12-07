import Raw45PadZipper
namespace BB6.Agent32Raw30OneREOneLAR39Macro
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45Pad
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

-- Exact literal 1RB0LD1RC1LF0RD1RE1LB0RE1LA1RC---0LA.
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, false, 3⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨true, false, 5⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, true, 4⟩)
  | 3, false => some (some ⟨true, false, 1⟩)
  | 3, true => some (some ⟨false, true, 4⟩)
  | 4, false => some (some ⟨true, false, 0⟩)
  | 4, true => some (some ⟨true, true, 2⟩)
  | 5, true => some (some ⟨false, false, 0⟩)
  | _, _ => none
inductive Phase where
  | X | C | T
  deriving DecidableEq, Repr
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def sect (p : Phase) (L R : List Bool) : Z0 :=
  match p with
  | .X => cfg 0 L (false::false::R)
  | .C => cfg 2 L R
  | .T => cfg 0 L (true::R)

structure S where
  phase : Phase
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr
def S.cfg (s : S) := sect s.phase s.left s.right

def raw (p : Phase) (L R : List Bool) : Option (Nat × S) :=
  match p, L, R with
  | .X, L, R => some (2, ⟨.C, [true,true] ++ L, R⟩)
  | .C, L, true::true::R => some (2, ⟨.C, [true,true] ++ L, R⟩)
  | .C, L, false::false::true::R => some (5, ⟨.C, [true,true,true] ++ L, R⟩)
  | .C, L, false::true::true::R => some (3, ⟨.C, [true,false,false] ++ L, R⟩)
  | .C, L, false::true::false::R => some (6, ⟨.X, L, [true] ++ R⟩)
  | .C, L, true::false::R => some (2, ⟨.T, L, [true] ++ R⟩)
  | .C, L, false::false::false::R => some (5, ⟨.T, [true] ++ L, [true] ++ R⟩)
  | .T, true::true::L, R => some (6, ⟨.T, L, [false,true] ++ R⟩)
  | .T, true::false::L, R => some (6, ⟨.X, L, [true] ++ R⟩)
  | .T, false::false::true::L, R => some (11, ⟨.T, L, [false,true,true] ++ R⟩)
  | .T, false::false::false::L, R => some (11, ⟨.X, L, [true,true] ++ R⟩)
  | .T, false::true::true::true::L, R => some (4, ⟨.T, L, [false,true,true,false] ++ R⟩)
  | .T, false::true::true::false::L, R => some (4, ⟨.X, L, [true,true,false] ++ R⟩)
  | _, _, _ => none

theorem raw_sound (p L R n s) (h : raw p L R = some (n,s)) :
    0 < n ∧ run0 table n (sect p L R) = some s.cfg := by
  fun_cases raw p L R <;> simp_all [raw, S.cfg] <;> obtain ⟨rfl,rfl⟩ := h <;> exact ⟨by decide, rfl⟩

theorem t010 (L R : List Bool) :
    run0 table 3 (sect .T ([false,true,false] ++ L) R) = some (cfg 5 L (false::true::true::false::R)) := by rfl

def zeros (n : Nat) := List.replicate n false
theorem zeros_eq (n : Nat) : SideEq [] (zeros n) := by
  induction n with
  | zero => exact sideRefl []
  | succ n ih => exact sideTrans zeroEq (sideCons rfl ih)
theorem padded (L : List Bool) : SideEq L (L ++ zeros 4) := by
  simpa only [List.append_nil] using sideAppend L (zeros_eq 4)
theorem sect_congr (p : Phase) {L L' R R' : List Bool}
    (hl : SideEq L L') (hr : SideEq R R') :
    Same (sect p L R) (sect p L' R') := by
  cases p
  · exact ⟨rfl, sideCons rfl hl, sideCons rfl hr⟩
  · exact ⟨rfl, sideCons (sideHead hr) hl, sideTail hr⟩
  · exact ⟨rfl, sideCons rfl hl, hr⟩

def mstep (s : S) : Option (Nat × S) :=
  raw s.phase (s.left ++ zeros 4) (s.right ++ zeros 4)
theorem macro_sound (s : S) (n : Nat) (t : S) (h : mstep s = some (n,t)) :
    0 < n ∧ Reach table n s.cfg t.cfg := by
  have hh := raw_sound _ _ _ _ _ h
  exact ⟨hh.1, inCongr (exactReach hh.2) (sameSymm (sect_congr s.phase (padded s.left) (padded s.right)))⟩

theorem raw_none (p : Phase) (L R : List Bool) (hl : 4 ≤ L.length) (hr : 4 ≤ R.length) :
    raw p L R = none ↔ p = .T ∧ L.take 3 = [false,true,false] := by
  cases p with
  | X => simp [raw]
  | C =>
    rcases R with _ | ⟨a,R⟩
    · simp at hr
    rcases R with _ | ⟨b,R⟩
    · simp at hr
    rcases R with _ | ⟨c,R⟩
    · simp at hr
    cases a <;> cases b <;> cases c <;> simp [raw]
  | T =>
    rcases L with _ | ⟨a,L⟩
    · simp at hl
    rcases L with _ | ⟨b,L⟩
    · simp at hl
    rcases L with _ | ⟨c,L⟩
    · simp at hl
    rcases L with _ | ⟨d,L⟩
    · simp at hl
    cases a <;> cases b <;> cases c <;> cases d <;> simp [raw]

theorem mstep_none (s : S) :
    mstep s = none ↔ s.phase = .T ∧ (s.left ++ zeros 4).take 3 = [false,true,false] := by
  unfold mstep
  exact raw_none _ _ _ (by simp [zeros]) (by simp [zeros])

def root : S := ⟨.X,[],[]⟩
theorem entry : Reach table 0 ⟨0,[],[]⟩ root.cfg := by
  refine ⟨⟨0,[],[]⟩,rfl,?_⟩
  exact ⟨rfl,zeroEq,zeroEq⟩
theorem arbitrary_of_closed (P : S → Prop) (h0 : P root)
    (hc : ∀ s, P s → ∃ n t, mstep s = some (n,t) ∧ P t)
    (k : Nat) :
    ∃ n s, k ≤ n ∧ P s ∧ Reach table n ⟨0,[],[]⟩ s.cfg := by
  induction k with
  | zero => exact ⟨0,root,by omega,h0,entry⟩
  | succ k ih =>
    obtain ⟨n,s,hn,hs,hr⟩ := ih
    obtain ⟨c,t,he,ht⟩ := hc s hs
    obtain ⟨hp,hm⟩ := macro_sound s c t he
    exact ⟨n+c,t,by omega,ht,joinR hr hm⟩

-- Conditional only: no invariant P is asserted for the authentic orbit.
theorem never_of_closed (P : S → Prop) (h0 : P root)
    (hc : ∀ s, P s → ∃ n t, mstep s = some (n,t) ∧ P t)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,s,ht,_,hr⟩ := arbitrary_of_closed P h0 hc n
  obtain ⟨c,hc,_⟩ := hr
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some c :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hc
  cases he : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [he] at hz
  | some z =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases h : run m n blank with
    | none => simp [h] at H
    | some _ => rfl

#print axioms raw_sound
#print axioms mstep_none
#print axioms never_of_closed
end BB6.Agent32Raw30OneREOneLAR39Macro
