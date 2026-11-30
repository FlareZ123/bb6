import G16Sparse

namespace G16

/-- A finite stream represented by a sequence of sparse words, each repeated
    an arbitrary number of times. -/
abbrev RWord := List (SparseWord × Nat)

def rDense : RWord → List (Option Signal)
  | [] => []
  | (w,n)::ws => repeatWord w.dense n ++ rDense ws

def SparseWord.repeated (w : SparseWord) : Nat → SparseWord
  | 0 => SparseWord.idle 0
  | n+1 => w.append (w.repeated n)

theorem SparseWord.dense_repeated (w : SparseWord) (n : Nat) :
    (w.repeated n).dense = repeatWord w.dense n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SparseWord.repeated,SparseWord.dense_append,repeatWord,ih]

theorem repeat_add (w : List (Option Signal)) (a b : Nat) :
    repeatWord w (a+b) = repeatWord w a ++ repeatWord w b := by
  induction a with
  | zero => simp [repeatWord]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,repeatWord,ih,repeatWord,List.append_assoc]

theorem repeat_mul (w : List (Option Signal)) (a b : Nat) :
    repeatWord (repeatWord w a) b = repeatWord w (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [repeatWord,ih,Nat.mul_succ,Nat.add_comm,repeat_add]

theorem rDense_append (a b : RWord) : rDense (a++b) = rDense a ++ rDense b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e; simp [rDense,ih,List.append_assoc]

/-- Try the only possible recurrent multipliers. Equality is independently
    checked by the replay function below, so this search is not trusted. -/
def choosePeriod (x : Nat) (w : SparseWord) (n : Nat) : Nat :=
  ([1,2,4,5] : List Nat).find? (fun p => p ≤ n && ((w.repeated p).eval x).1 == x) |>.getD 0

/-- Execute one repeated segment, using exact recurrence to compress output.
    Fuel limits the number of search/individual-block operations; exhaustion
    returns none, never a guessed stream. -/
def runRepeat : Nat → Nat → SparseWord → Nat → Option (Nat × RWord)
  | 0, _, _, _ => none
  | fuel+1, x, w, n =>
    if n=0 then some (x,[])
    else
      let p := choosePeriod x w n
      let (y,o) := (w.repeated p).eval x
      if 0 < p ∧ p ≤ n ∧ y = x then
        match runRepeat fuel x w (n%p) with
        | none => none
        | some (z,ws) => some (z,(o,n/p)::ws)
      else
        let (y,o) := w.eval x
        match runRepeat fuel y w (n-1) with
        | none => none
        | some (z,ws) => some (z,(o,1)::ws)

/-- Soundness of finite repeated-segment evaluation. The proof uses the
    verified sparse evaluator plus the equal-state block replay theorem. -/
theorem runRepeat_sound (fuel x n : Nat) (w : SparseWord) (z : Nat) (o : RWord)
    (h : runRepeat fuel x w n = some (z,o)) :
    block x (repeatWord w.dense n) = (z,rDense o) := by
  induction fuel generalizing x n z o with
  | zero => simp [runRepeat] at h
  | succ fuel ih =>
    by_cases hn : n=0
    · subst n; simp [runRepeat] at h; rcases h with ⟨rfl,rfl⟩; rfl
    · let p := choosePeriod x w n
      cases he : (w.repeated p).eval x with
      | mk y a =>
        simp only [runRepeat,ite_eq_right hn]
          at h
        change (if 0 < p ∧ p ≤ n ∧ ((w.repeated p).eval x).1 = x then
          (match runRepeat fuel x w (n%p) with
            | none => none
            | some (z,ws) => some (z,(((w.repeated p).eval x).2,n/p)::ws))
          else _) = _ at h
        rw [he] at h
        by_cases hp : 0 < p ∧ p ≤ n ∧ y = x
        · rw [ite_eq_left hp] at h
          have hq : y=x := hp.2.2
          cases hr : runRepeat fuel x w (n%p) with
          | none => simp [hr] at h
          | some zr =>
            obtain ⟨zz,os⟩ := zr
            simp [hr] at h
            obtain ⟨rfl,rfl⟩ := h
            have hrec := ih x (n%p) zz os hr
            have hcycle : (w.repeated p).eval x = (x,a) := by rw [he,hq]
            have hs := SparseWord.periodic (w.repeated p) x a hcycle (n/p)
            rw [SparseWord.dense_repeated,repeat_mul] at hs
            have hn' : n = p*(n/p)+n%p := (Nat.div_add_mod n p).symm
            rw [congrArg (repeatWord w.dense) hn',repeat_add,block_append,hs]
            simp [hrec,rDense]
        · rw [ite_eq_right hp] at h
          cases he' : w.eval x with
          | mk y' a' =>
            simp only [he'] at h
            cases hr : runRepeat fuel y' w (n-1) with
            | none => simp [hr] at h
            | some zr =>
              obtain ⟨zz,os⟩ := zr
              simp [hr] at h
              obtain ⟨rfl,rfl⟩ := h
              have hrec := ih y' (n-1) zz os hr
              have hs := w.eval_sound x
              rw [he'] at hs
              rw [congrArg (repeatWord w.dense) (show n=(n-1)+1 by omega),repeatWord,block_append,hs]
              simp [hrec,rDense,repeatWord]

def runRWord (fuel x : Nat) : RWord → Option (Nat × RWord)
  | [] => some (x,[])
  | (w,n)::ws =>
    match runRepeat fuel x w n with
    | none => none
    | some (y,a) =>
      match runRWord fuel y ws with
      | none => none
      | some (z,b) => some (z,a++b)

theorem runRWord_sound (fuel x : Nat) (w : RWord) (z : Nat) (o : RWord)
    (h : runRWord fuel x w = some (z,o)) : block x (rDense w) = (z,rDense o) := by
  induction w generalizing x z o with
  | nil => simp [runRWord] at h; rcases h with ⟨rfl,rfl⟩; rfl
  | cons e w ih =>
    obtain ⟨a,n⟩ := e
    cases he : runRepeat fuel x a n with
    | none => simp [runRWord,he] at h
    | some yr =>
      obtain ⟨y,b⟩ := yr
      cases ht : runRWord fuel y w with
      | none => simp [runRWord,he,ht] at h
      | some zr =>
        obtain ⟨zz,c⟩ := zr
        simp [runRWord,he,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [rDense,block_append,runRepeat_sound fuel x n a y b he,ih y zz c ht,rDense_append]

end G16
