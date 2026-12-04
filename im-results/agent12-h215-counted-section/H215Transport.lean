import Frontier
import H215Macro
namespace H215

def table : BB6Coverage.Machine
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => none
  | (1,false) => some ⟨true,true,2⟩
  | (1,true) => some ⟨false,false,3⟩
  | (2,false) => some ⟨false,false,1⟩
  | (2,true) => some ⟨false,true,4⟩
  | (3,false) => some ⟨true,false,1⟩
  | (3,true) => some ⟨true,false,2⟩
  | (4,false) => some ⟨true,true,3⟩
  | (4,true) => some ⟨true,true,5⟩
  | (5,false) => some ⟨true,true,3⟩
  | (5,true) => some ⟨true,true,0⟩

def toQ (q : Fin 6) : Q :=
  match q.val with
  | 0 => Q.A | 1 => Q.B | 2 => Q.C | 3 => Q.D | 4 => Q.E | _ => Q.F

def relative (c : BB6Coverage.Config) : Config :=
  ⟨toQ c.state, fun n => c.tape (c.head - ((n : Int) + 1)),
    fun n => c.tape (c.head + (n : Int))⟩

theorem relative_moveR (c : BB6Coverage.Config) (w : Bool) (q : Fin 6) :
  relative (BB6Coverage.applyMove c ⟨w,true,q⟩) =
    moveR (toQ q) w (relative c).l (relative c).r := by
  unfold relative BB6Coverage.applyMove moveR
  simp only [ite_true]
  congr 1
  · funext n
    cases n with
    | zero => simp [cons]
    | succ n =>
      simp only [cons]
      have h : c.head + 1 - (((n+1 : Nat) : Int) + 1) ≠ c.head := by omega
      simp only [ite_eq_right h]
      congr 1
      omega
  · funext n
    have h : c.head + 1 + (n : Int) ≠ c.head := by omega
    simp only [ite_eq_right h,tail]
    congr 1
    omega

theorem relative_moveL (c : BB6Coverage.Config) (w : Bool) (q : Fin 6) :
  relative (BB6Coverage.applyMove c ⟨w,false,q⟩) =
    moveL (toQ q) w (relative c).l (relative c).r := by
  unfold relative BB6Coverage.applyMove moveL
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  · funext n
    have h : c.head + -1 - ((n : Int) + 1) ≠ c.head := by omega
    simp only [ite_eq_right h,tail]
    congr 1
    omega
  · funext n
    cases n with
    | zero =>
      have h : c.head + -1 + (0 : Int) ≠ c.head := by omega
      change (if c.head + -1 + (0 : Int) = c.head then w else c.tape (c.head + -1 + (0 : Int))) = c.tape (c.head - ((0 : Int) + 1))
      rw [ite_eq_right h]
      congr 1
      omega
    | succ n =>
      cases n with
      | zero =>
        simp only [cons]
        change (if c.head + -1 + 1 = c.head then w else c.tape (c.head + -1 + 1)) = w
        have hz : c.head + -1 + 1 = c.head := by omega
        simp [hz]
      | succ n =>
        have h : c.head + -1 + ((n+1+1 : Nat) : Int) ≠ c.head := by omega
        simp only [ite_eq_right h,cons,tail]
        congr 1
        omega

theorem step_transport (c : BB6Coverage.Config) :
  (BB6Coverage.rawStep table c).map relative = step (relative c) := by
  have hq : c.state = 0 ∨ c.state = 1 ∨ c.state = 2 ∨ c.state = 3 ∨ c.state = 4 ∨ c.state = 5 := by omega
  have hs : (relative c).r 0 = c.tape c.head := by simp [relative]
  have hstate : (relative c).q = toQ c.state := rfl
  rcases hq with h|h|h|h|h|h <;>
    cases hb : c.tape c.head <;>
    simp only [BB6Coverage.rawStep, BB6Coverage.readSlot, h,hb,table,Option.map, step,hs,hstate] <;>
    first | rfl | rw [relative_moveR]; rfl | rw [relative_moveL]; rfl


theorem run_succ_end (n : Nat) (c : Config) :
  run (n+1) c = (run n c).bind step := by
  rw [run_add]
  cases run n c <;> simp [run]

theorem run_transport (n : Nat) (c : BB6Coverage.Config) :
  (BB6Coverage.run table n c).map relative = run n (relative c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ_end]
    change ((BB6Coverage.run table n c).bind (BB6Coverage.rawStep table)).map relative = _
    cases h : BB6Coverage.run table n c with
    | none => simp [h] at ih; rw [← ih]; rfl
    | some d => simp [h] at ih; rw [← ih]; exact step_transport d

theorem lift_run {n : Nat} {c : BB6Coverage.Config} {d : Config}
  (h : run n (relative c) = some d) :
  ∃ e, BB6Coverage.run table n c = some e ∧ relative e = d := by
  have ht := run_transport n c
  rw [h] at ht
  cases hraw : BB6Coverage.run table n c with
  | none => simp [hraw] at ht
  | some e => exact ⟨e, rfl, Option.some.inj (by simpa only [hraw, Option.map] using ht)⟩

theorem lift_edge_drain {c : BB6Coverage.Config} (k j : Nat) (l : Tape)
  (h : relative c = A0 (pre [true,true] (P k (J j l))) (cons true blank)) :
  ∃ e, BB6Coverage.run table (10+(6*k+9)*j) c = some e ∧
    relative e = B1 (P k l) (K (Z j blank)) := by
  apply lift_run
  rw [h]
  exact edge_drain k j l

#print axioms lift_edge_drain
theorem lift_defect_drain {c : BB6Coverage.Config} (k j : Nat) (l r : Tape)
  (h : relative c = B1 (P (k+2*j) (ZZ l)) (K r)) :
  ∃ e, BB6Coverage.run table (j*(6*k+6*j+15)) c = some e ∧
    relative e = B1 (P k (ZZ (Ones j l))) (K (Z j r)) := by
  apply lift_run
  rw [h]
  exact defect_drain_iter k j l r

#print axioms lift_defect_drain
end H215
