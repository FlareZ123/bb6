import F368Coverage
import F368GroupEquivalence

namespace F368.Equivalence
open F368
open BB6.Coverage

/-- Literal physical tables, with their unique unassigned entry interpreted as halt. -/
def sourceTable (i : Nat) (q : Fin 6) (b : Bool) : SimpleInstruction :=
  (instr i (qDecode q) b).map fun (w,dir,t) => (w,dir,qCode t)

def mirror (c : BB6.Coverage.Config) : BB6.Coverage.Config :=
  ⟨c.state,-c.head,fun x => c.tape (-x)⟩

def projectV (i : Nat) (c : BB6.Coverage.Config) : F368.Config :=
  project (if reflected i then mirror c else c)

private theorem mirror_move (c : BB6.Coverage.Config) (q : Fin 6) (w dir : Bool) :
    mirror (absoluteMove c q w dir) = absoluteMove (mirror c) q w (!dir) := by
  cases dir <;> simp [mirror,absoluteMove] <;> constructor
  all_goals first | omega | (funext x; simp [show (-x = c.head) ↔ x = -c.head by omega] <;> rfl)

private theorem projectV_q (i : Nat) (c : BB6.Coverage.Config) :
    (projectV i c).q = qDecode c.state := by
  unfold projectV; split <;> rfl

private theorem projectV_read (i : Nat) (c : BB6.Coverage.Config) :
    (projectV i c).r 0 = c.tape c.head := by
  unfold projectV; split <;> simp [project,mirror]

private theorem projectV_move (i : Nat) (c : BB6.Coverage.Config) (q : Q) (w dir : Bool) :
    projectV i (absoluteMove c (qCode q) w dir) =
      if dir != reflected i then moveR q w (projectV i c).l (projectV i c).r
      else moveL q w (projectV i c).l (projectV i c).r := by
  cases h : reflected i <;> cases dir <;> simp [projectV,h]
  · rw [project_left,q_decode_code]
  · rw [project_right,q_decode_code]
  · rw [mirror_move]; simp; rw [project_right,q_decode_code]
  · rw [mirror_move]; simp; rw [project_left,q_decode_code]

theorem source_tick (i : Nat) (c : BB6.Coverage.Config) :
    (tick (sourceTable i) c).map (projectV i) = vStep i (projectV i c) := by
  unfold vStep
  rw [projectV_q,projectV_read]
  unfold sourceTable tick
  cases h : instr i (qDecode c.state) (c.tape c.head) with
  | none => simp [h]
  | some x =>
    rcases x with ⟨w,dir,q⟩
    simp only [h,Option.map_some]
    exact congrArg some (projectV_move i c q w dir)

theorem source_blank (i : Nat) : projectV i BB6.Coverage.blank = a blank blank := by
  unfold projectV; split <;> rfl

theorem source_run (i n : Nat) :
    (BB6.Coverage.run (tick (sourceTable i)) n).map (projectV i) = vRun i n (a blank blank) := by
  induction n with
  | zero => exact congrArg some (source_blank i)
  | succ n ih =>
    rw [show n+1 = n+1 from rfl,vRun_add,← ih]
    change ((BB6.Coverage.run (tick (sourceTable i)) n).bind (tick (sourceTable i))).map (projectV i) = _
    cases h : BB6.Coverage.run (tick (sourceTable i)) n with
    | none => rfl
    | some c =>
      change (tick (sourceTable i) c).map (projectV i) = vRun i 1 (projectV i c)
      rw [source_tick]
      cases e : vStep i (projectV i c) <;> simp [vRun,e]

private theorem source_none (i n : Nat) :
    BB6.Coverage.run (tick (sourceTable i)) n = none ↔ vRun i n (a blank blank) = none := by
  have hs := source_run i n
  cases h : BB6.Coverage.run (tick (sourceTable i)) n <;> simp [h] at hs ⊢ <;> simp [← hs]

private theorem source_some (i n : Nat) :
    (BB6.Coverage.run (tick (sourceTable i)) n).isSome = true ↔
      (vRun i n (a blank blank)).isSome = true := by
  have hs := source_run i n
  cases h : BB6.Coverage.run (tick (sourceTable i)) n <;> simp [h] at hs ⊢ <;> simp [← hs]

/-- Source-semantic first halting query, with the final transition counted. -/
theorem source_halts_iff (i n : Nat) : HaltsAt (tick (sourceTable i)) n ↔ FirstHalt i n := by
  constructor
  · intro h
    have hn : n>0 := by
      cases n with
      | zero => simp [HaltsAt,BB6.Coverage.run] at h
      | succ n => omega
    have hz : BB6.Coverage.run (tick (sourceTable i)) n = none := by
      cases e : BB6.Coverage.run (tick (sourceTable i)) n <;> simp_all [HaltsAt]
    exact ⟨(source_none i n).mp hz,(source_some i (n-1)).mp (h.2 _ (by omega))⟩
  · intro h
    have hn : n>0 := by
      cases n with
      | zero => simp [FirstHalt,vRun] at h
      | succ n => omega
    constructor
    · rw [(source_none i n).mpr h.1]; rfl
    · intro k hk
      apply (source_some i k).mpr
      cases e : vRun i k (a blank blank) with
      | some t => rfl
      | none =>
        have eq : n-1=k+(n-1-k) := by omega
        have hs := h.2
        rw [eq,vRun_add,e] at hs
        contradiction

theorem source_nonhalt_iff (i : Nat) (hi : i<15) :
    (∀ n, (BB6.Coverage.run (tick (sourceTable i)) n).isSome = true) ↔
      ∀ k, (macroRun k commonRoot).2.isSome = true := by
  rw [← blank_iff i hi]
  constructor
  · intro h n; exact (source_some i n).mp (h n)
  · intro h n; exact (source_some i n).mpr (h n)

theorem source_all_equivalent (i j : Nat) (hi : i<15) (hj : j<15) :
    (∀ n, (BB6.Coverage.run (tick (sourceTable i)) n).isSome = true) ↔
    (∀ n, (BB6.Coverage.run (tick (sourceTable j)) n).isSome = true) :=
  (source_nonhalt_iff i hi).trans (source_nonhalt_iff j hj).symm

/-- Any literal's halting score is bounded by that of one of the three
pointwise dominant literal machines. -/
theorem source_dominance (i n : Nat) (hi : i<15) (h : HaltsAt (tick (sourceTable i)) n) :
    ∃ m, HaltsAt (tick (sourceTable (dominator i))) m ∧ n≤m := by
  obtain ⟨m,hm,hle⟩ := first_halt_dominated i n hi ((source_halts_iff i n).mp h)
  exact ⟨m,(source_halts_iff (dominator i) m).mpr hm,hle⟩

def Bounded (i B : Nat) : Prop := ∀ n, HaltsAt (tick (sourceTable i)) n → n≤B

theorem group_bound (B : Nat) (h0 : Bounded 0 B) (h6 : Bounded 6 B) (h7 : Bounded 7 B) :
    ∀ i<15, Bounded i B := by
  intro i hi n hn
  obtain ⟨m,hm,hle⟩ := source_dominance i n hi hn
  rcases dominator_roster i with e|e|e <;> rw [e] at hm
  · exact Nat.le_trans hle (h0 m hm)
  · exact Nat.le_trans hle (h6 m hm)
  · exact Nat.le_trans hle (h7 m hm)

/-- Ensure index zero is exactly the source table already used by F368. -/
theorem source_zero : sourceTable 0 = F368.table := by
  funext q b
  rw [← q_code_decode q]
  cases qDecode q <;> cases b <;> rfl

#print axioms source_tick
#print axioms source_halts_iff
#print axioms source_all_equivalent
#print axioms source_dominance
#print axioms group_bound
#print axioms source_zero
end F368.Equivalence
