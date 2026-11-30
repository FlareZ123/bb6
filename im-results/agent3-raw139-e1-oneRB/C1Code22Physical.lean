import C1Code22Boundary
namespace BB6.Agent3C1Code22
open BB6Coverage BB6Coverage.FAR
open BB6.Agent3ExcursionCounter (ZConfig ZRep zrun_sound run_append)

theorem bitAt_append_zeros (r : List Bool) (n i : Nat) :
    bitAt (r ++ List.replicate n false) i = bitAt r i := by
  induction r generalizing i with
  | nil =>
    simp only [List.nil_append,bitAt]
    induction n generalizing i with
    | zero => rfl
    | succ n ih => cases i <;> simp [List.replicate_succ,bitAt,ih]
  | cons b r ih => cases i <;> simp [bitAt,ih]

theorem pad_rep {c : Config} {l r : List Bool} (h : ZRep c (cfg 4 l r)) :
    ZRep c (cfg 4 l (pad r)) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  change c.tape (c.head + (i : Int)) = bitAt (pad r) i
  change c.tape (c.head + (i : Int)) = bitAt (r ++ List.replicate 4 false) i
  rw [bitAt_append_zeros]
  exact h.2.2 i

/-- Total iteration, accumulating successful primitive moves and stopping
    permanently at the first D0 query. Padding is representation-only. -/
def trace : Nat → Outcome
  | 0 => ret 4 [] [true,false,true]
  | n+1 =>
    let o := trace n
    if o.hole then o
    else add o.steps (returnStep o.config.left (nextCase o.config.right))

theorem trace_state (n : Nat) :
    (trace n).config.state = (if (trace n).hole then 3 else 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : (trace n).hole with
    | true => simpa [trace,h] using ih
    | false => simpa [trace,h,add] using macro_state (trace n).config.left (nextCase (trace n).config.right)

theorem trace_bad_read (n : Nat) :
    (trace n).hole = true → (trace n).config.right.headD false = false := by
  induction n with
  | zero => intro h; contradiction
  | succ n ih =>
    cases h : (trace n).hole with
    | true => simpa [trace,h] using ih
    | false => simpa [trace,h,add] using macro_bad_read (trace n).config.left (nextCase (trace n).config.right)

theorem trace_good (n : Nat) :
    (trace n).hole = false → Good (trace n).config.left := by
  induction n with
  | zero => intro _; exact .nil
  | succ n ih =>
    cases h : (trace n).hole with
    | true => simpa [trace,h] using ih
    | false => simpa [trace,h,add] using macro_good (ih h) (nextCase (trace n).config.right)

theorem trace_next_hazard (n : Nat) (hn : (trace n).hole = false) :
    (trace (n+1)).hole = dangerous (trace n).config.left (nextCase (trace n).config.right) := by
  simp only [trace,hn,Bool.false_eq_true,ite_false,add]
  exact macro_hole (trace_good n hn) _

theorem trace_sound (m : Machine) (hm : compatible machine m) (n : Nat) :
    ∃ c, run m (trace n).steps blank = some c ∧ ZRep c (trace n).config := by
  induction n with
  | zero =>
    have hb : ZRep blank (cfg 0 [] []) := ⟨rfl,rep_blank⟩
    exact zrun_sound machine m hm 4 hb root
  | succ n ih =>
    obtain ⟨c,hc,hr⟩ := ih
    cases h : (trace n).hole with
    | true => exact ⟨c,by simpa [trace,h] using hc,by simpa [trace,h] using hr⟩
    | false =>
      have hs : (trace n).config.state = 4 := by simpa [h] using trace_state n
      have hr' : ZRep c (cfg 4 (trace n).config.left (trace n).config.right) := by
        exact ⟨hr.1.trans hs,hr.2⟩
      have hp := pad_rep hr'
      have ht := macro_sound (trace n).config.left (nextCase (trace n).config.right)
      obtain ⟨d,hd,hrep⟩ := zrun_sound machine m hm _ hp ht
      exact ⟨d,by simp [trace,h,add,run_append,hc,hd],by simpa [trace,h,add] using hrep⟩

theorem trace_time (h : ∀ n, (trace n).hole = false) (n : Nat) : n+4 ≤ (trace n).steps := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [trace,h n,Bool.false_eq_true,ite_false,add]
    have hp := macro_positive (trace n).config.left (nextCase (trace n).config.right)
    omega

theorem never_of_safe (h : ∀ n, (trace n).hole = false) (m : Machine)
    (hm : compatible machine m) : NeverHalts m := by
  intro k
  obtain ⟨c,hc,_⟩ := trace_sound m hm k
  have ht := trace_time h k
  cases hk : run m k blank with
  | some _ => rfl
  | none =>
    have he : (trace k).steps = k + ((trace k).steps-k) := by omega
    have hnone : run m (trace k).steps blank = none := by
      rw [he]
      exact run_none_add m blank k _ hk
    simp [hc] at hnone

def haltCompletion : Machine := fun s => (machine s).getD none

theorem haltCompletion_compatible : compatible machine haltCompletion := by
  intro s t h
  simp [haltCompletion,h]

theorem halt_of_hole (n : Nat) (hn : (trace n).hole = true) :
    run haltCompletion ((trace n).steps+1) blank = none := by
  obtain ⟨c,hc,hr⟩ := trace_sound haltCompletion haltCompletion_compatible n
  have hs : c.state = 3 := hr.1.trans (by simpa [hn] using trace_state n)
  have hread : c.tape c.head = false := (rep_read hr.2).trans (trace_bad_read n hn)
  have hq : readSlot c = (3,false) := by simp [readSlot,hs,hread]
  simp only [run,hc,Option.bind_some,rawStep,hq]
  rfl

theorem exact_halt_of_hole (n : Nat) (hn : (trace n).hole = true) :
    HaltsAfter haltCompletion (trace n).steps := by
  obtain ⟨c,hc,_⟩ := trace_sound haltCompletion haltCompletion_compatible n
  exact ⟨by simp [hc],halt_of_hole n hn⟩

theorem cover_iff_safe : Cover NeverHalts machine ↔ ∀ n, (trace n).hole = false := by
  constructor
  · intro h n
    cases hn : (trace n).hole with
    | false => rfl
    | true =>
      have hnever := h.sound haltCompletion haltCompletion_compatible ((trace n).steps+1)
      rw [halt_of_hole n hn] at hnever
      contradiction
  · intro h
    exact .leaf _ (never_of_safe h)

#print axioms trace_sound
#print axioms trace_next_hazard
#print axioms exact_halt_of_hole
#print axioms cover_iff_safe
end BB6.Agent3C1Code22
