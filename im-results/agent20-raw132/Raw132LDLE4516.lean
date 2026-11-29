import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20Raw132LDLE4516
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Literal 1LE residual4516. C1 is the only unassigned transition. -/
def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,false,0⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 3, false => some (some ⟨false,true,4⟩)
  | 3, true => some (some ⟨true,true,0⟩)
  | 4, false => some (some ⟨true,false,3⟩)
  | 4, true => some (some ⟨true,false,4⟩)
  | 5, false => some (some ⟨true,true,2⟩)
  | 5, true => some (some ⟨false,false,5⟩)
  | _, _ => none

/-- A and B denote runs of 3 and 6 ones; the suffix denotes the next zero gap.
    End denotes the final run of six ones followed by the implicit blank tail. -/
inductive Tok where
  | a3 | a6 | a13 | b1 | b3 | b6 | b8 | endB
  deriving DecidableEq, Repr

def oneRun : Tok → List Bool
  | .a3 | .a6 | .a13 => [true,true,true]
  | _ => [true,true,true,true,true,true]

def gap : Tok → List Bool
  | .a3 | .b3 => [false,false,false]
  | .a6 | .b6 => [false,false,false,false,false,false]
  | .a13 => [false,false,false,false,false,false,false,false,false,false,false,false,false]
  | .b1 => [false]
  | .b8 => [false,false,false,false,false,false,false,false]
  | .endB => []

def encode : List Tok → List Bool
  | [] => []
  | t::w => oneRun t ++ gap t ++ encode w

def blockA : List Bool := [true,true,true,true,true,false]
def blockB : List Bool := [true,true,true,true,true,true,true,true,false]
def blockPair : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false]
def block : Tok → List Bool
  | .a3 | .a6 | .a13 => blockA
  | _ => blockB

def frameD : List Bool := [true,false]
def frameC : List Bool := [false,true,true,true,false]
def base : List Bool := [true,true,true,true,true,true,true,true,true,true]
def config (w : List Tok) : Z0 := ⟨5,[],[false,false,false,false,false,false,false,false,false,false,false] ++ encode w⟩

/-- Four right-language states. 'a' follows A3, 'b' follows A13/B3/B8,
    'c' follows A6/B1. The B6-to-end and B1-pair edges are inlined. -/
inductive Phase where
  | start | a | b | c
  deriving DecidableEq, Repr

inductive Lang : Phase → List Tok → Prop where
  | start3 : Lang .a w → Lang .start (.a3::w)
  | start6 : Lang .c w → Lang .start (.a6::w)
  | a3 : Lang .a w → Lang .a (.a3::w)
  | a6 : Lang .c w → Lang .a (.a6::w)
  | a13 : Lang .b w → Lang .a (.a13::w)
  | a8 : Lang .b w → Lang .a (.b8::w)
  | aPair3 : Lang .b w → Lang .a (.b1::.b3::w)
  | aPair6 : Lang .a [.b1,.b6,.endB]
  | aPairEnd : Lang .a [.b1,.endB]
  | b3 : Lang .a w → Lang .b (.a3::w)
  | b6 : Lang .c w → Lang .b (.a6::w)
  | b13 : Lang .b w → Lang .b (.a13::w)
  | bPair3 : Lang .b w → Lang .b (.b1::.b3::w)
  | bPair6 : Lang .b [.b1,.b6,.endB]
  | bPairEnd : Lang .b [.b1,.endB]
  | bEnd : Lang .b [.endB]
  | c3 : Lang .b w → Lang .c (.b3::w)
  | c6 : Lang .c [.b6,.endB]
  | cEnd : Lang .c [.endB]

theorem aPair_of_c {w} (h : Lang .c w) : Lang .a (.b1::w) := by
  cases h with
  | c3 h => exact .aPair3 h
  | c6 => exact .aPair6
  | cEnd => exact .aPairEnd

/-- Whole macro, following the first long zero gap or the terminal blank.
    The two recursive rules transform an arbitrarily long scanned prefix. -/
inductive Rewrite : List Tok → List Tok → Prop where
  | throughA : Rewrite w v → Rewrite (.a3::w) (.a3::v)
  | throughPair : Rewrite w v → Rewrite (.b1::.b3::w) (.a13::v)
  | stopA6 (w : List Tok) : Rewrite (.a6::w) (.a3::.b1::w)
  | stopA13 (w : List Tok) : Rewrite (.a13::w) (.a3::.b8::w)
  | stopB8 (w : List Tok) : Rewrite (.b8::w) (.a6::.b3::w)
  | stopPair6 (w : List Tok) : Rewrite (.b1::.b6::w) (.a13::.b1::w)
  | endB : Rewrite [.endB] [.a6,.endB]
  | endPair : Rewrite [.b1,.endB] [.a13,.endB]

theorem Rewrite.nonempty {w v} (h : Rewrite w v) : w ≠ [] := by
  cases h <;> simp

/-- Exact regular-language closure. Only the three scan contexts are needed.
    The copy context c is consumed by the stop or paired-token rules. -/
theorem rewrite_exists {s w} (h : Lang s w) :
    (s = .start ∨ s = .a ∨ s = .b) →
    ∃ v, Rewrite w v ∧ Lang s v := by
  induction h with
  | start3 h ih =>
    intro _
    obtain ⟨v,hr,hv⟩ := ih (Or.inr (Or.inl rfl))
    exact ⟨_, .throughA hr, .start3 hv⟩
  | start6 h ih =>
    intro _
    exact ⟨_, .stopA6 _, .start3 (aPair_of_c h)⟩
  | a3 h ih =>
    intro _
    obtain ⟨v,hr,hv⟩ := ih (Or.inr (Or.inl rfl))
    exact ⟨_, .throughA hr, .a3 hv⟩
  | a6 h ih =>
    intro _
    exact ⟨_, .stopA6 _, .a3 (aPair_of_c h)⟩
  | a13 h ih =>
    intro _
    exact ⟨_, .stopA13 _, .a3 (.a8 h)⟩
  | a8 h ih =>
    intro _
    exact ⟨_, .stopB8 _, .a6 (.c3 h)⟩
  | aPair3 h ih =>
    intro _
    obtain ⟨v,hr,hv⟩ := ih (Or.inr (Or.inr rfl))
    exact ⟨_, .throughPair hr, .a13 hv⟩
  | aPair6 =>
    intro _
    exact ⟨_, .stopPair6 _, .a13 .bPairEnd⟩
  | aPairEnd =>
    intro _
    exact ⟨_, .endPair, .a13 .bEnd⟩
  | b3 h ih =>
    intro _
    obtain ⟨v,hr,hv⟩ := ih (Or.inr (Or.inl rfl))
    exact ⟨_, .throughA hr, .b3 hv⟩
  | b6 h ih =>
    intro _
    exact ⟨_, .stopA6 _, .b3 (aPair_of_c h)⟩
  | b13 h ih =>
    intro _
    exact ⟨_, .stopA13 _, .b3 (.a8 h)⟩
  | bPair3 h ih =>
    intro _
    obtain ⟨v,hr,hv⟩ := ih (Or.inr (Or.inr rfl))
    exact ⟨_, .throughPair hr, .b13 hv⟩
  | bPair6 =>
    intro _
    exact ⟨_, .stopPair6 _, .b13 .bPairEnd⟩
  | bPairEnd =>
    intro _
    exact ⟨_, .endPair, .b13 .bEnd⟩
  | bEnd =>
    intro _
    exact ⟨_, .endB, .b6 .cEnd⟩
  | c3 h ih => intro hp; simp at hp
  | c6 => intro hp; simp at hp
  | cEnd => intro hp; simp at hp

/-- Rightward encoding of a run into the left stack. -/
def dEntry (w : List Tok) (L : List Bool) : Z0 :=
  match w with
  | [] => ⟨3,frameD ++ L,[]⟩
  | t::u => ⟨3,frameD ++ block t ++ L,gap t ++ encode u⟩

def cCost : Tok → Nat
  | .a3 | .a6 | .a13 => 11
  | _ => 26

def dCost : Tok → Nat
  | .a3 | .a6 | .a13 => 14
  | _ => 29

theorem init (R : List Bool) :
    run0 table 123 ⟨5,[],[false,false,false,false,false,false,false,false,false,false,false] ++ R⟩ = some ⟨2,frameC ++ base,R⟩ := by rfl

theorem enterC (t : Tok) (w : List Tok) (L : List Bool) :
    run0 table (cCost t) ⟨2,frameC ++ L,encode (t::w)⟩ =
      some (dEntry (t::w) L) := by
  cases t <;> rfl

theorem enterD (t : Tok) (w : List Tok) (L : List Bool) :
    run0 table (dCost t) ⟨3,frameD ++ L,[false,false,false] ++ encode (t::w)⟩ =
      some (dEntry (t::w) L) := by
  cases t <;> rfl

theorem enterCAny (w : List Tok) (hw : w ≠ []) (L : List Bool) :
    ∃ k, run0 table k ⟨2,frameC ++ L,encode w⟩ = some (dEntry w L) := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons t u => exact ⟨cCost t, enterC t u L⟩

theorem enterDAny (w : List Tok) (hw : w ≠ []) (L : List Bool) :
    ∃ k, run0 table k ⟨3,frameD ++ L,[false,false,false] ++ encode w⟩ = some (dEntry w L) := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons t u => exact ⟨dCost t, enterD t u L⟩

/-- A gap of one joins two B runs into a single return block of 15 ones. -/
theorem pairStep (L R : List Bool) :
    run0 table 37 ⟨3,frameD ++ blockB ++ L,[false,true,true,true,true,true,true] ++ R⟩ =
      some ⟨3,frameD ++ blockPair ++ L,R⟩ := by rfl

theorem stopD (L R : List Bool) :
    run0 table 30 ⟨3,frameD ++ L,[false,false,false,false,false] ++ R⟩ =
      some ⟨5,L,[false,true,true,true,true,true,true] ++ R⟩ := by rfl

theorem stopEnd (L : List Bool) :
    run0 table 30 ⟨3,frameD ++ L,[]⟩ =
      some ⟨5,L,[false,true,true,true,true,true,true]⟩ := by rfl

/-- Exact leftward return identities, with arbitrary two-sided tails. -/
theorem retA (L R : List Bool) :
    run0 table 18 ⟨5,blockA ++ L,[false] ++ R⟩ =
      some ⟨5,L,[false] ++ encode [.a3] ++ R⟩ := by rfl

theorem retB (L R : List Bool) :
    run0 table 21 ⟨5,blockB ++ L,[false] ++ R⟩ =
      some ⟨5,L,[false] ++ encode [.a6] ++ R⟩ := by rfl

theorem retPair (L R : List Bool) :
    run0 table 28 ⟨5,blockPair ++ L,[false] ++ R⟩ =
      some ⟨5,L,[false] ++ encode [.a13] ++ R⟩ := by rfl

theorem finish (R : List Bool) :
    run0 table 10 ⟨5,base,[false] ++ R⟩ = some ⟨5,[],[false,false,false,false,false,false,false,false,false,false,false] ++ R⟩ := by rfl

/-- The recursive macro relation is sound against the primitive partial table.
    Every induction consumes a whole token or a B1/B3 pair, not a time cutoff. -/
theorem Rewrite.drun {w v} (h : Rewrite w v) (L : List Bool) :
    ∃ k, run0 table k (dEntry w L) = some ⟨5,L,[false] ++ encode v⟩ := by
  induction h generalizing L with
  | @throughA w v h ih =>
    obtain ⟨d,hd⟩ := enterDAny w h.nonempty (blockA ++ L)
    obtain ⟨k,hk⟩ := ih (blockA ++ L)
    exact ⟨d+k+18, join0 (join0 hd hk) (retA L (encode v))⟩
  | @throughPair w v h ih =>
    obtain ⟨d,hd⟩ := enterDAny w h.nonempty (blockPair ++ L)
    obtain ⟨k,hk⟩ := ih (blockPair ++ L)
    have h0 := pairStep L ([false,false,false] ++ encode w)
    exact ⟨37+d+k+28, join0 (join0 (join0 h0 hd) hk) (retPair L (encode v))⟩
  | stopA6 w =>
    have h0 := stopD (blockA ++ L) ([false] ++ encode w)
    exact ⟨30+18, join0 h0 (retA L (encode (.b1::w)))⟩
  | stopA13 w =>
    have h0 := stopD (blockA ++ L) ([false,false,false,false,false,false,false,false] ++ encode w)
    exact ⟨30+18, join0 h0 (retA L (encode (.b8::w)))⟩
  | stopB8 w =>
    have h0 := stopD (blockB ++ L) ([false,false,false] ++ encode w)
    exact ⟨30+21, join0 h0 (retB L (encode (.b3::w)))⟩
  | stopPair6 w =>
    have h0 := pairStep L ([false,false,false,false,false,false] ++ encode w)
    have h1 := stopD (blockPair ++ L) ([false] ++ encode w)
    exact ⟨37+30+28, join0 (join0 h0 h1) (retPair L (encode (.b1::w)))⟩
  | endB =>
    exact ⟨30+21, join0 (stopEnd (blockB ++ L)) (retB L (encode [.endB]))⟩
  | endPair =>
    exact ⟨37+30+28, join0 (join0 (pairStep L []) (stopEnd (blockPair ++ L))) (retPair L (encode [.endB]))⟩

theorem Rewrite.run {w v} (h : Rewrite w v) :
    ∃ k, 0 < k ∧ run0 table k (config w) = some (config v) := by
  obtain ⟨d,hd⟩ := enterCAny w h.nonempty base
  obtain ⟨k,hk⟩ := h.drun base
  exact ⟨123+d+k+10, by omega,
    join0 (join0 (join0 (init (encode w)) hd) hk) (finish (encode v))⟩

def seed : List Tok := [.a6,.b6,.endB]
theorem seed_lang : Lang .start seed := .start6 .c6
theorem first : run0 table 885 ⟨0,[],[]⟩ = some (config seed) := by rfl

theorem invariant_step {w} (hw : Lang .start w) :
    ∃ v k, Lang .start v ∧ 0 < k ∧ run0 table k (config w) = some (config v) := by
  obtain ⟨v,hr,hv⟩ := rewrite_exists hw (Or.inl rfl)
  obtain ⟨k,hk,he⟩ := hr.run
  exact ⟨v,k,hv,hk,he⟩

theorem unbounded_prefixes (n : Nat) :
    ∃ t w, n ≤ t ∧ Lang .start w ∧ run0 table t ⟨0,[],[]⟩ = some (config w) := by
  induction n with
  | zero => exact ⟨885,seed,by omega,seed_lang,first⟩
  | succ n ih =>
    obtain ⟨t,w,ht,hw,he⟩ := ih
    obtain ⟨v,k,hv,hk,hr⟩ := invariant_step hw
    exact ⟨t+k,v,by omega,hv,join0 he hr⟩

/-- Bridge every compatible completion to the original raw-machine semantics. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := unbounded_prefixes n
  have hz : (zrun table t start).map project = some (config w) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms rewrite_exists
#print axioms Rewrite.drun
#print axioms invariant_step
#print axioms never

end BB6.Agent20Raw132LDLE4516
