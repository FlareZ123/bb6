import Raw131F224Word
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131F224

def tile (a : Bool) : List Bool :=
  if a then [true,true,true,true,false,true,false] else [true,true,true,false,true,false]
def phase (a : Bool) : List Bool :=
  if a then [true,false,true,false,true,true,true] else [false,true,false,true,true,true]
def lead (a : Bool) : List Bool := if a then [true] else []
def zeroLead (a : Bool) : List Bool := if a then [false] else []
def tileWord (as : List Bool) : List Bool := as.flatMap tile
def phaseWord (as : List Bool) : List Bool := as.flatMap phase

/-- Both tiles reset the reverse sweep's mode, independently of the tail. -/
theorem tile_step {a g R V} (h : WordStep g R V) :
    WordStep (!a) (tile a ++ R) (phase a ++ V) := by
  cases a
  · exact .oneE (.oneG (.oneE (.block h)))
  · exact .oneG (.oneE (.oneG (.oneE (.block h))))

theorem tile_word_step {as : List Bool} {g R V} (h : WordStep g R V) :
    ∃ k, WordStep k (tileWord as ++ R) (phaseWord as ++ V) := by
  induction as with
  | nil => exact ⟨g,h⟩
  | cons a as ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨!a,by simpa [tileWord,phaseWord,List.flatMap_cons,List.append_assoc] using tile_step (a:=a) hk⟩

theorem phase_decomp (a : Bool) :
    phase a = lead a ++ [false,true,false] ++ [true,true,true] := by cases a <;> rfl

theorem shift_tile (a : Bool) :
    [true,true,true] ++ phase a = tile a ++ [true,true,true] := by cases a <;> rfl

theorem phase_word_shift (as : List Bool) :
    [true,true,true] ++ phaseWord as = tileWord as ++ [true,true,true] := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [phaseWord,tileWord,List.flatMap_cons] at *
    rw [←List.append_assoc,shift_tile,List.append_assoc,ih,←List.append_assoc]

theorem phase_word_decomp (a : Bool) (as : List Bool) :
    phaseWord (a::as) = lead a ++ [false,true,false] ++ tileWord as ++ [true,true,true] := by
  change phase a ++ phaseWord as = _
  rw [phase_decomp,List.append_assoc,phase_word_shift]
  simp only [List.append_assoc]

def shiftedTail (g : Bool) (W : List Bool) : List Bool :=
  if g then [true,false,true] ++ W else [false,true,false] ++ W

/-- The second sweep shifts one tile to the right boundary; the old leading
    tile contributes only a possible zero at the left boundary. -/
theorem phase_second {a as g R W} (h : WordStep g R W) :
    WordStep a (phaseWord (a::as) ++ R)
      (zeroLead a ++ tileWord as ++ [true,true,true] ++ shiftedTail g W) := by
  have hh : WordStep (!g) ([true,true,true] ++ R) (shiftedTail g W) := by
    cases g
    · exact .oneE (.oneG (.oneE h))
    · exact .oneG (.oneE (.oneG h))
  obtain ⟨k,hk⟩ := tile_word_step (as:=as) hh
  have hb : WordStep false ([false,true,false] ++ (tileWord as ++ ([true,true,true] ++ R)))
      ([true,true,true] ++ (phaseWord as ++ shiftedTail g W)) := WordStep.block hk
  have he : [true,true,true] ++ (phaseWord as ++ shiftedTail g W) =
      (tileWord as ++ [true,true,true]) ++ shiftedTail g W := by
    rw [← List.append_assoc, phase_word_shift]
  rw [he] at hb
  rw [phase_word_decomp]
  cases a
  · simpa [lead,zeroLead,List.append_assoc] using hb
  · simpa [lead,zeroLead,List.append_assoc] using WordStep.oneE hb

/-- Exact two-sweep rule for an arbitrary nonempty prefix of transparent tiles. -/
theorem two_sweep {a as g h R V W} (h₁ : WordStep g R V) (h₂ : WordStep h V W) :
    WordStep (!a) (tileWord (a::as) ++ R) (phaseWord (a::as) ++ V) ∧
    WordStep a (phaseWord (a::as) ++ V)
      (zeroLead a ++ tileWord as ++ [true,true,true] ++ shiftedTail h W) := by
  constructor
  · obtain ⟨k,hk⟩ := tile_word_step (as:=as) h₁
    simpa [tileWord,phaseWord,List.flatMap_cons,List.append_assoc] using tile_step (a:=a) hk
  · exact phase_second h₂

/-- The scanner's stop cases are disjoint from every successful word step. -/
theorem word_step_safe {g R V} (h : WordStep g R V) : ¬ Bad R := by
  induction h with
  | oneE h ih => intro hb; cases hb; contradiction
  | oneG h ih => intro hb; cases hb; contradiction
  | block h ih => intro hb; cases hb; contradiction
  | turn1 => intro hb; cases hb
  | turn2 => intro hb; cases hb
  | turn3 => intro hb; cases hb
  | empty => intro hb; cases hb
  | short1 => intro hb; cases hb
  | short2 => intro hb; cases hb
  | short3 => intro hb; cases hb
  | blockShort => intro hb; cases hb

/-- The word relation specifies a unique output and mode. -/
theorem word_step_unique {g R V} (h : WordStep g R V) :
    ∀ {k W}, WordStep k R W → g = k ∧ V = W := by
  induction h <;> intro k W hw <;> cases hw <;> try exact ⟨rfl,rfl⟩
  all_goals grind

/-- A successful word step is an actual positive-time original-machine macro. -/
theorem word_step_macro {g R V} (h : WordStep g R V) : ∃ n, Macro R V n := by
  obtain ⟨n,W,hm⟩ := macro_total_of_not_bad R (word_step_safe h)
  obtain ⟨k,hk⟩ := macro_word hm
  have he := (word_step_unique h hk).2
  exact ⟨n,he ▸ hm⟩

theorem bad_one_iff (R : List Bool) : Bad (true::R) ↔ Bad R := by
  constructor
  · intro h; cases h; assumption
  · exact Bad.one

theorem bad_block_iff (R : List Bool) : Bad (false::true::false::R) ↔ Bad R := by
  constructor
  · intro h; cases h; assumption
  · exact Bad.block

theorem bad_tile_iff (a : Bool) (R : List Bool) : Bad (tile a ++ R) ↔ Bad R := by
  cases a <;> simp only [tile,Bool.false_eq_true,if_false,if_true,List.cons_append,List.nil_append,bad_one_iff,bad_block_iff]

theorem bad_tile_word_iff (as : List Bool) (R : List Bool) : Bad (tileWord as ++ R) ↔ Bad R := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change Bad ((tile a ++ tileWord as) ++ R) ↔ Bad R
    rw [List.append_assoc,bad_tile_iff,ih]

theorem bad_phase_word_iff (a : Bool) (as : List Bool) (R : List Bool) :
    Bad (phaseWord (a::as) ++ R) ↔ Bad R := by
  rw [phase_word_decomp]
  cases a <;> simp only [lead,Bool.false_eq_true,if_false,if_true,List.append_assoc,List.cons_append,List.nil_append,bad_one_iff,bad_block_iff,bad_tile_word_iff]

theorem two_sweep_macro {a as g h R V W} (h₁ : WordStep g R V) (h₂ : WordStep h V W) :
    ∃ n m, Macro (tileWord (a::as) ++ R) (phaseWord (a::as) ++ V) n ∧
      Macro (phaseWord (a::as) ++ V)
        (zeroLead a ++ tileWord as ++ [true,true,true] ++ shiftedTail h W) m := by
  obtain ⟨hA,hB⟩ := two_sweep (a:=a) (as:=as) h₁ h₂
  obtain ⟨n,hn⟩ := word_step_macro hA
  obtain ⟨m,hm⟩ := word_step_macro hB
  exact ⟨n,m,hn,hm⟩

#print axioms two_sweep_macro
#print axioms bad_tile_word_iff
#print axioms bad_phase_word_iff
#print axioms word_step_macro
#print axioms tile_word_step
#print axioms phase_second
#print axioms two_sweep
end BB6.Agent46Raw131F224
