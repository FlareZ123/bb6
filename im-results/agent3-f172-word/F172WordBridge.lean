import F172Word
import FastThreeHoleAudit

namespace BB6.Agent3F172Bridge
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent3F172 (C Ray cons tail table)

def codes : List Nat := [7,14,11,9,14,7,22,16,0,18,24,6]
def ctr : PartialMachine := fromCodes codes
def tableMove (s : Slot) : Option Move := (table s.1 s.2).map fun (w,d,q) => ⟨w,d,q⟩
def closed : Machine := tableMove

theorem table_match (s : Slot) : ctr s = (tableMove s).map some := by
  rcases s with ⟨q,b⟩
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hlt := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hcases with h | h | h | h | h | h <;> subst q <;> cases b <;> rfl

-- Observe the physical tape relative to its head, with no loss of a read bit.
def observe (c : Config) : C := ⟨c.state,
  fun n => c.tape (c.head - (n : Int) - 1),
  fun n => c.tape (c.head + (n : Int))⟩

def moveC (mv : Move) (c : C) : C :=
  if mv.right then ⟨mv.next, cons mv.write c.l, tail c.r⟩
  else ⟨mv.next, tail c.l, cons (c.l 0) (cons mv.write (tail c.r))⟩

theorem observe_move (mv : Move) (c : Config) :
    observe (applyMove c mv) = moveC mv (observe c) := by
  rcases mv with ⟨w,d,q⟩
  cases d with
  | false =>
    simp only [observe,applyMove,moveC,Bool.false_eq_true,ite_false]
    congr 1
    · funext n
      simp only [tail]
      split
      · omega
      · congr 1; omega
    · funext n
      cases n with
      | zero =>
        simp only [cons]
        split
        · omega
        · congr 1; omega
      | succ n =>
        cases n with
        | zero =>
          simp only [cons]
          split
          · rfl
          · omega
        | succ n =>
          simp only [cons,tail]
          split
          · omega
          · congr 1; omega
  | true =>
    simp only [observe,applyMove,moveC,ite_true]
    congr 1
    · funext n
      cases n with
      | zero =>
        simp only [cons]
        split
        · rfl
        · omega
      | succ n =>
        simp only [cons]
        split
        · omega
        · congr 1; omega
    · funext n
      simp only [tail]
      split
      · omega
      · congr 1; omega

theorem observed_slot (c : Config) : (observe c).q = c.state ∧ (observe c).r 0 = c.tape c.head := by
  constructor
  · rfl
  · simp [observe]


theorem step_eq (c : C) : BB6.Agent3F172.step c =
    (tableMove (c.q,c.r 0)).map (fun mv => moveC mv c) := by
  unfold BB6.Agent3F172.step tableMove moveC
  cases ht : table c.q (c.r 0) with
  | none => rfl
  | some v => rcases v with ⟨w,d,q⟩; rfl

theorem step_sound (m : Machine) (hm : compatible ctr m) (c : Config) (d : C)
    (hs : BB6.Agent3F172.step (observe c) = some d) :
    ∃ c', rawStep m c = some c' ∧ observe c' = d := by
  rw [step_eq,(observed_slot c).1,(observed_slot c).2] at hs
  change (tableMove (readSlot c)).map (fun mv => moveC mv (observe c)) = some d at hs
  cases ht : tableMove (readSlot c) with
  | none => simp [ht] at hs
  | some mv =>
    have hctr : ctr (readSlot c) = some (some mv) := by rw [table_match,ht]; rfl
    have hmv := hm _ _ hctr
    refine ⟨applyMove c mv, ?_, ?_⟩
    · simp [rawStep,hmv]
    · rw [observe_move]
      simpa [ht] using hs

theorem run_sound (m : Machine) (hm : compatible ctr m) (n : Nat) (c : Config) (d : C)
    (hs : BB6.Agent3F172.run n (observe c) = some d) :
    ∃ c', BB6Coverage.run m n c = some c' ∧ observe c' = d := by
  induction n generalizing c with
  | zero => exact ⟨c,rfl,Option.some.inj hs⟩
  | succ n ih =>
    cases ht : BB6.Agent3F172.step (observe c) with
    | none => simp [BB6.Agent3F172.run,ht] at hs
    | some e =>
      obtain ⟨c',hc',he⟩ := step_sound m hm c e ht
      have hh : BB6.Agent3F172.run n (observe c') = some d := by
        rw [he]; simpa [BB6.Agent3F172.run,ht] using hs
      obtain ⟨c'',hc'',hd⟩ := ih c' hh
      refine ⟨c'',?_,hd⟩
      rw [show n+1=1+n by omega, BB6Coverage.run_append]
      have h1 : BB6Coverage.run m 1 c = some c' := by simpa [BB6Coverage.run] using hc'
      rw [h1]; exact hc''

theorem conditional_never (h : ∀ n, ∃ w, BB6.Agent3F172.orbit n = some w)
    (m : Machine) (hm : compatible ctr m) : NeverHalts m := by
  intro n
  obtain ⟨d,hd⟩ := BB6.Agent3F172.nonhalt_iff_word.mpr h n
  have hb : observe blank = BB6.Agent3F172.initial := rfl
  rw [← hb] at hd
  obtain ⟨c,hc,_⟩ := run_sound m hm n blank d hd
  change (BB6Coverage.run m n blank).isSome = true
  rw [hc]; rfl

theorem conditional_weighted (h : ∀ n, ∃ w, BB6.Agent3F172.orbit n = some w)
    (B : Nat) : Cover (WeightedBound B) ctr := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hn := conditional_never h m hm (k+1)
  change (BB6Coverage.run m (k+1) blank).isSome = true at hn
  rw [hk.2] at hn
  contradiction

theorem step_exact (c : Config) :
    BB6.Agent3F172.step (observe c) = (rawStep closed c).map observe := by
  rw [step_eq,(observed_slot c).1,(observed_slot c).2]
  change (tableMove (readSlot c)).map (fun mv => moveC mv (observe c)) = _
  unfold rawStep closed
  cases ht : tableMove (readSlot c) with
  | none => simp
  | some mv => simp [observe_move]

theorem run_exact (n : Nat) (c : Config) :
    BB6.Agent3F172.run n (observe c) = (BB6Coverage.run closed n c).map observe := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega, BB6Coverage.run_append]
    have h1 : BB6Coverage.run closed 1 c = rawStep closed c := by
      simp [BB6Coverage.run]
    rw [h1]
    change (BB6.Agent3F172.step (observe c)).bind (BB6.Agent3F172.run n) = _
    rw [step_exact]
    cases hs : rawStep closed c with
    | none => rfl
    | some c' => exact ih c'

theorem never_iff_word :
    NeverHalts closed ↔ (∀ n, ∃ w, BB6.Agent3F172.orbit n = some w) := by
  rw [← BB6.Agent3F172.nonhalt_iff_word]
  constructor
  · intro h n
    have hn := h n
    change (BB6Coverage.run closed n blank).isSome = true at hn
    have hb : observe blank = BB6.Agent3F172.initial := rfl
    rw [← hb,run_exact]
    cases hr : BB6Coverage.run closed n blank with
    | none => simp [hr] at hn
    | some c => exact ⟨observe c,rfl⟩
  · intro h n
    obtain ⟨d,hd⟩ := h n
    have hb : observe blank = BB6.Agent3F172.initial := rfl
    rw [← hb,run_exact] at hd
    change (BB6Coverage.run closed n blank).isSome = true
    cases hr : BB6Coverage.run closed n blank with
    | none => simp [hr] at hd
    | some c => rfl

#print axioms table_match
#print axioms conditional_weighted
#print axioms never_iff_word
end BB6.Agent3F172Bridge
