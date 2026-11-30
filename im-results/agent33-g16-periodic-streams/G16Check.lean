import G16Seek

namespace G16

/-- Evaluate a repeated word with a separate constant-time passive case. -/
def runRepeatFast (fuel x : Nat) (w : SparseWord) (n : Nat) : Option (Nat × RWord) :=
  match w.seek with
  | none => some (x+n*w.mass,[(SparseWord.idle w.length,n)])
  | some _ => runRepeat fuel x w n

theorem repeat_length (w : List (Option Signal)) (n : Nat) : (repeatWord w n).length = n*w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord,ih,Nat.succ_mul,Nat.add_comm]

theorem repeat_idle (k n : Nat) : repeatWord (List.replicate k (none : Option Signal)) n = List.replicate (n*k) none := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord,ih,Nat.succ_mul,← List.replicate_append_replicate,Nat.add_comm]

theorem runRepeatFast_sound (fuel x n : Nat) (w : SparseWord) (z : Nat) (o : RWord)
    (h : runRepeatFast fuel x w n = some (z,o)) : block x (repeatWord w.dense n) = (z,rDense o) := by
  have hs := w.seek_sound
  cases he : w.seek with
  | none =>
    rw [he] at hs
    simp [runRepeatFast,he] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [block_passive _ _ (noActive_repeat _ _ hs)]
    have hm : (List.map passiveMass (repeatWord w.dense n)).sum = n*w.mass := by
      change mass (repeatWord w.dense n) = _
      rw [mass_repeat,sparse_mass_sound]
    simp [rDense,repeat_idle,SparseWord.dense_idle,repeat_length,SparseWord.dense_length,hm]
  | some data =>
    simp [runRepeatFast,he] at h
    exact runRepeat_sound fuel x n w z o h

def runRWordFast (fuel x : Nat) : RWord → Option (Nat × RWord)
  | [] => some (x,[])
  | (w,n)::ws => do
    let (y,a) ← runRepeatFast fuel x w n
    let (z,b) ← runRWordFast fuel y ws
    return (z,a++b)

theorem runRWordFast_sound (fuel x : Nat) (w : RWord) (z : Nat) (o : RWord)
    (h : runRWordFast fuel x w = some (z,o)) : block x (rDense w) = (z,rDense o) := by
  induction w generalizing x z o with
  | nil => simp [runRWordFast] at h; rcases h with ⟨rfl,rfl⟩; rfl
  | cons e w ih =>
    obtain ⟨a,n⟩ := e
    cases he : runRepeatFast fuel x a n with
    | none => simp [runRWordFast,he] at h
    | some yr =>
      obtain ⟨y,b⟩ := yr
      cases ht : runRWordFast fuel y w with
      | none => simp [runRWordFast,he,ht] at h
      | some zr =>
        obtain ⟨zz,c⟩ := zr
        simp [runRWordFast,he,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [rDense,block_append,runRepeatFast_sound fuel x n a y b he,ih y zz c ht,rDense_append]

/-- A total finite-orbit checker. False includes resource exhaustion; true
    certifies every source top event in the input word. -/
def checkRWord (repeatFuel topFuel : Nat) : Nat → List Nat → RWord → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | fuel+1, [x], w =>
    match rSeek w with
    | none => true
    | some (m,u,r) =>
      match topSafe topFuel (x+m+u) with
      | none => false
      | some ys => checkRWord repeatFuel topFuel fuel ys r
  | fuel+1, x::y::ys, w =>
    match runRWordFast repeatFuel x w with
    | none => false
    | some (_,o) => checkRWord repeatFuel topFuel fuel (y::ys) o

theorem checkRWord_sound (repeatFuel topFuel fuel : Nat) (xs : List Nat) (w : RWord)
    (h : checkRWord repeatFuel topFuel fuel xs w = true) : Safe xs (rDense w) := by
  induction fuel generalizing xs w with
  | zero => simp [checkRWord] at h
  | succ fuel ih =>
    cases xs with
    | nil => simp [checkRWord] at h
    | cons x xs =>
      cases xs with
      | nil =>
        have hs := rSeek_sound w
        cases hr : rSeek w with
        | none =>
          rw [hr] at hs
          exact safe_passive x _ hs
        | some data =>
          obtain ⟨m,u,r⟩ := data
          rw [hr] at hs
          obtain ⟨pre,hno,hm,hd⟩ := hs
          cases ht : topSafe topFuel (x+m+u) with
          | none => simp [checkRWord,hr,ht] at h
          | some ys =>
            simp [checkRWord,hr,ht] at h
            rw [hd]
            apply safe_top x u topFuel pre (rDense r) ys hno
            · rw [show (pre.map passiveMass).sum = m from hm]; exact ht
            · exact ih ys r h
      | cons y ys =>
        cases he : runRWordFast repeatFuel x w with
        | none => simp [checkRWord,he] at h
        | some data =>
          obtain ⟨z,o⟩ := data
          simp [checkRWord,he] at h
          apply safe_cons
          rw [runRWordFast_sound repeatFuel x w z o he]
          exact ih (y::ys) o h

/-- The initial input is exactly the source map's unit step. -/
def initialWord (n : Nat) : RWord := [(⟨[(0,.active 4)],0⟩,n)]

theorem initialWord_dense (n : Nat) : rDense (initialWord n) = List.replicate n (some (.active 4)) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [initialWord,rDense,repeatWord,SparseWord.dense,denseEvents,List.replicate_succ] using ih

end G16
