import BB6Coverage
import F368Macro
namespace F368
open BB6.Coverage

def qCode : Q → Fin 6
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def qDecode (q : Fin 6) : Q :=
  match q.val with
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

theorem q_code_decode (q : Fin 6) : qCode (qDecode q) = q := by
  have h : ∀ q : Fin 6, qCode (qDecode q) = q := by decide
  exact h q

theorem q_decode_code (q : Q) : qDecode (qCode q) = q := by cases q <;> rfl

-- F368 = 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD
-- The `---` row is instantiated to halt; proof that it is never read
-- transfers to every completion of the one-hole table.
def table (q : Fin 6) (b : Bool) : SimpleInstruction :=
  match qDecode q,b with
  | .A,false => some (true,true,1)
  | .A,true => some (false,true,2)
  | .B,false => some (false,false,0)
  | .B,true => some (false,true,0)
  | .C,false => some (false,false,3)
  | .C,true => some (false,true,0)
  | .D,false => some (true,false,4)
  | .D,true => none
  | .E,false => some (false,false,5)
  | .E,true => some (true,false,1)
  | .F,false => some (true,false,0)
  | .F,true => some (true,false,3)

def project (c : BB6.Coverage.Config) : F368.Config :=
  ⟨qDecode c.state,fun i => c.tape (c.head - (Int.ofNat i + 1)),
    fun i => c.tape (c.head + Int.ofNat i)⟩

def absoluteMove (c : BB6.Coverage.Config) (q : Fin 6) (w dir : Bool) : BB6.Coverage.Config :=
  ⟨q,if dir then c.head+1 else c.head-1,fun i => if i = c.head then w else c.tape i⟩

theorem project_right (c : BB6.Coverage.Config) (q : Fin 6) (w : Bool) :
    project (absoluteMove c q w true) = moveR (qDecode q) w (project c).l (project c).r := by
  simp only [absoluteMove, project, moveR, ite_true]
  congr 1
  · funext i
    cases i with
    | zero => simp [cons]
    | succ i =>
      simp [cons]
      have e : c.head + 1 - (↑i + 1 + 1) = c.head - (↑i + 1) := by omega
      rw [e]
      simp only [ite_eq_right (by omega : c.head - (↑i + 1) ≠ c.head)]
  · funext i
    simp [tail]
    have e : c.head + 1 + (↑i : Int) = c.head + (↑i + 1) := by omega
    rw [e]
    simp only [ite_eq_right (by omega : c.head + (↑i + 1) ≠ c.head)]

theorem project_left (c : BB6.Coverage.Config) (q : Fin 6) (w : Bool) :
    project (absoluteMove c q w false) = moveL (qDecode q) w (project c).l (project c).r := by
  simp only [absoluteMove, project, moveL]
  congr 1
  · funext i
    simp [tail]
    have e : c.head - 1 - ((↑i : Int) + 1) = c.head - (↑i + 1 + 1) := by omega
    rw [e]
    simp only [ite_eq_right (by omega : c.head - (↑i + 1 + 1) ≠ c.head)]
  · funext i
    cases i with
    | zero => simp [cons]; intro h; omega
    | succ i =>
      cases i with
      | zero => simp [cons]
      | succ i =>
        simp [cons,tail]
        have e : c.head - 1 + (↑i + 1 + 1 : Int) = c.head + (↑i + 1) := by omega
        rw [e]
        simp only [ite_eq_right (by omega : c.head + (↑i + 1) ≠ c.head)]

theorem tick_project (c : BB6.Coverage.Config) :
    (tick table c).map project = step (project c) := by
  have hread : (project c).r 0 = c.tape c.head := by simp [project]
  change (tick table c).map project = (match (project c).q,(project c).r 0 with
  | .A,false => some (moveR .B true (project c).l (project c).r)
  | .A,true => some (moveR .C false (project c).l (project c).r)
  | .B,false => some (moveL .A false (project c).l (project c).r)
  | .B,true => some (moveR .A false (project c).l (project c).r)
  | .C,false => some (moveL .D false (project c).l (project c).r)
  | .C,true => some (moveR .A false (project c).l (project c).r)
  | .D,false => some (moveL .E true (project c).l (project c).r)
  | .D,true => none
  | .E,false => some (moveL .F false (project c).l (project c).r)
  | .E,true => some (moveL .B true (project c).l (project c).r)
  | .F,false => some (moveL .A true (project c).l (project c).r)
  | .F,true => some (moveL .D true (project c).l (project c).r))
  rw [hread]
  change _ = (match qDecode c.state,c.tape c.head with
  | .A,false => some (moveR .B true (project c).l (project c).r)
  | .A,true => some (moveR .C false (project c).l (project c).r)
  | .B,false => some (moveL .A false (project c).l (project c).r)
  | .B,true => some (moveR .A false (project c).l (project c).r)
  | .C,false => some (moveL .D false (project c).l (project c).r)
  | .C,true => some (moveR .A false (project c).l (project c).r)
  | .D,false => some (moveL .E true (project c).l (project c).r)
  | .D,true => none
  | .E,false => some (moveL .F false (project c).l (project c).r)
  | .E,true => some (moveL .B true (project c).l (project c).r)
  | .F,false => some (moveL .A true (project c).l (project c).r)
  | .F,true => some (moveL .D true (project c).l (project c).r))
  cases hs : qDecode c.state <;> cases hb : c.tape c.head <;>
    simp only [tick,table,hs,hb,Option.map_some,Option.map_none] <;>
    first | rfl | (apply congrArg some; first | exact project_right c _ _ | exact project_left c _ _)

theorem project_blank : project BB6.Coverage.blank = a blank blank := rfl

theorem run_project (n : Nat) :
    (BB6.Coverage.run (tick table) n).map project = run n (a blank blank) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1 = n+1 from rfl, run_add]
    change ((BB6.Coverage.run (tick table) n).bind (tick table)).map project =
      (run n (a blank blank)).bind (run 1)
    rw [← ih]
    cases h : BB6.Coverage.run (tick table) n with
    | none => rfl
    | some c =>
      change (tick table c).map project = (step (project c)).bind some
      rw [tick_project]
      cases step (project c) <;> rfl

theorem source_nonhalt_iff_macro :
    (∀ n, (BB6.Coverage.run (tick table) n).isSome = true) ↔
      (∀ k, (macroRun k (.A blank blank)).2.isSome = true) := by
  rw [← no_primitive_halt_iff]
  change (∀ n, (BB6.Coverage.run (tick table) n).isSome = true) ↔
    (∀ n, (run n (a blank blank)).isSome = true)
  constructor <;> intro h n <;> have hn := h n <;> have he := run_project n <;>
    cases e : BB6.Coverage.run (tick table) n <;> simp [e] at hn he ⊢ <;> simp [← he] at *

-- Any replacement of D1 has exactly the same run if the macro is total.
def completion (m : SimpleMachine) : Prop := ∀ q b, (q,b) ≠ ((3 : Fin 6),true) → m q b = table q b

theorem nonhalt_completion (m : SimpleMachine) (hm : completion m)
    (hmacro : ∀ k, (macroRun k (.A blank blank)).2.isSome = true) :
    ∀ n, (BB6.Coverage.run (tick m) n).isSome = true := by
  have h := source_nonhalt_iff_macro.mpr hmacro
  have hagree (n : Nat) : TableAgreesOnTrace table m n := by
    intro k hk c hc
    have hs := h (k+1)
    change ((BB6.Coverage.run (tick table) k).bind (tick table)).isSome = true at hs
    rw [hc] at hs
    have hne : (c.state,c.tape c.head) ≠ ((3 : Fin 6),true) := by
      intro he
      have hq := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change c.state = 3 at hq
      change c.tape c.head = true at hb
      have hn : table (3 : Fin 6) true = none := rfl
      simp only [Option.bind_some,tick,hq,hb,hn] at hs
      contradiction
    exact (hm _ _ hne).symm
  intro n
  rw [← table_trace_preserves_run table m n (hagree n) n (Nat.le_refl n)]
  exact h n

#print axioms tick_project
#print axioms source_nonhalt_iff_macro
#print axioms nonhalt_completion
end F368
