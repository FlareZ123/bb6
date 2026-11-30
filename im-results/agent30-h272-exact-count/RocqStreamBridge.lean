import Frontier

/-! Direct semantic correspondence for the centered stream model in BusyCoq
TM.v. The external theorem is NOT an axiom of this module. Each stream is
represented extensionally by its observations at natural indices. -/
namespace BB6.Agent30RocqStream
open BB6Coverage
abbrev Side := Nat → Bool

def cons (b : Bool) (s : Side) : Side
  | 0 => b
  | n+1 => s n

def tail (s : Side) : Side := fun n => s (n+1)

structure Centered where
  q : Fin 6
  l : Side
  cur : Bool
  r : Side

def centerBlank : Centered := ⟨0,fun _ => false,false,fun _ => false⟩
def query (c : Centered) : Slot := (c.q,c.cur)
def left (c : Centered) (w : Bool) (q : Fin 6) : Centered :=
  ⟨q,tail c.l,c.l 0,cons w c.r⟩
def right (c : Centered) (w : Bool) (q : Fin 6) : Centered :=
  ⟨q,cons w c.l,c.r 0,tail c.r⟩

/-- Mirrors BusyCoq TM.step_left / step_right, not its executable simulator. -/
inductive Step (m : Machine) : Centered → Centered → Prop where
  | L (c : Centered) (w : Bool) (q : Fin 6) :
      m (query c) = some ⟨w,false,q⟩ → Step m c (left c w q)
  | R (c : Centered) (w : Bool) (q : Fin 6) :
      m (query c) = some ⟨w,true,q⟩ → Step m c (right c w q)

/-- Mirrors BusyCoq TM.multistep_0 / multistep_S (first-step recursion). -/
inductive Multi (m : Machine) : Nat → Centered → Centered → Prop where
  | zero (c : Centered) : Multi m 0 c c
  | succ {n : Nat} {c d e : Centered} :
      Step m c d → Multi m n d e → Multi m (n+1) c e

def Halted (m : Machine) (c : Centered) : Prop := m (query c) = none
def HaltsIn (m : Machine) (n : Nat) : Prop :=
  ∃ c, Multi m n centerBlank c ∧ Halted m c

def symbol (c : Centered) : Int → Bool
  | .ofNat 0 => c.cur
  | .ofNat (n+1) => c.r n
  | .negSucc n => c.l n

def absolute (c : Centered) (h : Int) : Config := ⟨c.q,h,fun i => symbol c (i-h)⟩

theorem symbol_right (c : Centered) (w : Bool) (q : Fin 6) (i : Int) :
    symbol (right c w q) i = if i = -1 then w else symbol c (i+1) := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have hn : (Int.negSucc (n+1):Int) ≠ -1 := by omega
      have hs : (Int.negSucc (n+1):Int)+1=Int.negSucc n := by omega
      simp [symbol,right,cons,hn,hs]

theorem symbol_left (c : Centered) (w : Bool) (q : Fin 6) (i : Int) :
    symbol (left c w q) i = if i = 1 then w else symbol c (i-1) := by
  cases i with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have hn : (Int.ofNat (n+2):Int) ≠ 1 := by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add]
          omega
        have hs : (Int.ofNat (n+2):Int)-1=Int.ofNat (n+1) := by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add]
          omega
        change c.r n = if (Int.ofNat (n+2):Int)=1 then w else symbol c ((Int.ofNat (n+2):Int)-1)
        rw [if_neg hn,hs]
        rfl

theorem read_absolute (c : Centered) (h : Int) : readSlot (absolute c h) = query c := by
  simp [absolute,query,symbol]

theorem absolute_left (c : Centered) (h : Int) (w : Bool) (q : Fin 6) :
    applyMove (absolute c h) ⟨w,false,q⟩ = absolute (left c w q) (h-1) := by
  simp only [applyMove,absolute,Bool.false_eq_true,ite_false]
  congr 1
  funext i
  rw [symbol_left]
  have h₁ : i-(h-1)=1 ↔ i=h := by omega
  have h₂ : i-(h-1)-1=i-h := by omega
  simp [h₁,h₂]
  split <;> simp_all

theorem absolute_right (c : Centered) (h : Int) (w : Bool) (q : Fin 6) :
    applyMove (absolute c h) ⟨w,true,q⟩ = absolute (right c w q) (h+1) := by
  simp only [applyMove,absolute,ite_true]
  congr 1
  funext i
  rw [symbol_right]
  have h₁ : i-(h+1)=-1 ↔ i=h := by omega
  have h₂ : i-(h+1)+1=i-h := by omega
  simp [h₁,h₂]
  split <;> simp_all

theorem abs_blank : absolute centerBlank 0 = blank := by
  unfold absolute centerBlank blank
  congr 1
  funext i
  simp only [Int.sub_zero]
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem step_forward {m : Machine} {c d : Centered} (h : Step m c d) (p : Int) :
    ∃ p', rawStep m (absolute c p) = some (absolute d p') := by
  cases h with
  | L w q h => exact ⟨p-1,by simp [rawStep,read_absolute,h,absolute_left]⟩
  | R w q h => exact ⟨p+1,by simp [rawStep,read_absolute,h,absolute_right]⟩

theorem step_backward {m : Machine} {c : Centered} {d : Config} {p : Int}
    (h : rawStep m (absolute c p) = some d) :
    ∃ e p', Step m c e ∧ d = absolute e p' := by
  rw [rawStep,read_absolute] at h
  cases hm : m (query c) with
  | none => simp [hm] at h
  | some mv =>
    rcases mv with ⟨w,b,q⟩
    cases b
    · exact ⟨left c w q,p-1,.L c w q hm,by simpa [hm,absolute_left] using h.symm⟩
    · exact ⟨right c w q,p+1,.R c w q hm,by simpa [hm,absolute_right] using h.symm⟩

theorem run_first (m : Machine) (n : Nat) (c : Config) :
    run m (n+1) c = (rawStep m c).bind (run m n) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [run,ih]
    cases hs : rawStep m c <;> simp [hs,run]

theorem multi_forward {m : Machine} {n : Nat} {c d : Centered} (h : Multi m n c d) (p : Int) :
    ∃ p', run m n (absolute c p) = some (absolute d p') := by
  induction h generalizing p with
  | zero => exact ⟨p,rfl⟩
  | succ hs _ ih =>
    obtain ⟨p',hp⟩ := step_forward hs p
    obtain ⟨p'',hr⟩ := ih p'
    exact ⟨p'',by rw [run_first,hp]; exact hr⟩

theorem multi_backward {m : Machine} {n : Nat} {c : Centered} {d : Config} {p : Int}
    (h : run m n (absolute c p) = some d) :
    ∃ e p', Multi m n c e ∧ d = absolute e p' := by
  induction n generalizing c p with
  | zero => exact ⟨c,p,.zero c,Option.some.inj h.symm⟩
  | succ n ih =>
    rw [run_first] at h
    cases hs : rawStep m (absolute c p) with
    | none => simp [hs] at h
    | some f =>
      obtain ⟨e,p',he,hf⟩ := step_backward hs
      rw [hs,hf] at h
      obtain ⟨g,p'',hg,hd⟩ := ih h
      exact ⟨g,p'',.succ he hg,hd⟩

theorem halted_iff (m : Machine) (c : Centered) (p : Int) :
    Halted m c ↔ rawStep m (absolute c p) = none := by
  unfold Halted rawStep
  rw [read_absolute]
  cases m (query c) <;> simp

/-- Exact ordinary-step preservation, both directions, for every table. -/
theorem haltsIn_iff (m : Machine) (n : Nat) : HaltsIn m n ↔ HaltsAfter m n := by
  constructor
  · rintro ⟨c,hc,hh⟩
    obtain ⟨p,hp⟩ := multi_forward hc 0
    rw [abs_blank] at hp
    exact ⟨by simp [hp],by rw [run,hp]; exact (halted_iff m c p).mp hh⟩
  · rintro ⟨hs,hh⟩
    cases hr : run m n blank with
    | none => simp [hr] at hs
    | some c =>
      have hrc : run m n (absolute centerBlank 0) = some c := by rwa [abs_blank]
      obtain ⟨e,p,he,hc⟩ := multi_backward hrc
      rw [run,hr,hc] at hh
      exact ⟨e,he,(halted_iff m e p).mpr hh⟩

/-- Finite definedness, including for nonhalting certificates. -/
theorem definedThrough_iff (m : Machine) (n : Nat) :
    (∃ c, Multi m n centerBlank c) ↔ (run m n blank).isSome = true := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨p,hp⟩ := multi_forward hc 0
    rw [abs_blank] at hp
    simp [hp]
  · intro h
    cases hr : run m n blank with
    | none => simp [hr] at h
    | some c =>
      have hrc : run m n (absolute centerBlank 0) = some c := by rwa [abs_blank]
      obtain ⟨e,p,he,_⟩ := multi_backward hrc
      exact ⟨e,he⟩

#print axioms definedThrough_iff
#print axioms haltsIn_iff
#print axioms multi_forward
#print axioms multi_backward
end BB6.Agent30RocqStream
