import H215ExitMore
namespace H215.Compressed
structure Seg where
  word : List Bool
  phase : Nat
  len : Nat
deriving Repr, DecidableEq
abbrev Word := List Seg
def period (s : Seg) : Nat := max 1 s.word.length
def value (s : Seg) (i : Nat) : Bool := s.word.getD ((s.phase+i)%period s) false
def shift (s : Seg) (n : Nat) : Seg := ⟨s.word,s.phase+n,s.len-n⟩
def read : Word → Tape
  | [],_ => false
  | s::xs,i => if i<s.len then value s i else read xs (i-s.len)
def drop : Word → Nat → Word
  | [],_ => []
  | s::xs,n => if n<s.len then shift s n::xs else drop xs (n-s.len)
def push (w : List Bool) (n : Nat) (t : Word) : Word :=
  ⟨w,0,w.length*n⟩::t
def zeroSeg : Seg := ⟨[false],0,0⟩
theorem value_shift (s : Seg) (n i : Nat) : value (shift s n) i = value s (n+i) := by
  simp only [value,shift,period]
  rw [Nat.add_assoc]
theorem read_drop (t : Word) (n i : Nat) : read (drop t n) i = read t (n+i) := by
  induction t generalizing n i with
  | nil => rfl
  | cons s xs ih =>
    by_cases h : n < s.len
    · simp only [drop,ite_eq_left h,read]
      change (if i < s.len-n then value (shift s n) i else read xs (i-(s.len-n))) =
        (if n+i < s.len then value s (n+i) else read xs (n+i-s.len))
      by_cases hi : i < s.len-n
      · have hh : n+i < s.len := by omega
        simp only [ite_eq_left hi,ite_eq_left hh,value_shift]
      · have hh : ¬ n+i < s.len := by omega
        simp only [ite_eq_right hi,ite_eq_right hh]
        congr 1; omega
    · have hh : ¬ n+i < s.len := by omega
      simp only [drop,ite_eq_right h,read,ite_eq_right hh,ih]
      congr 1; omega

theorem pre_at (w : List Bool) (t : Tape) (i : Nat) :
    pre w t i = if i < w.length then w.getD i false else t (i-w.length) := by
  induction w generalizing i with
  | nil => simp [pre]
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change pre w t i = if i+1 < w.length+1 then (b::w).getD (i+1) false else t (i+1-(w.length+1))
      rw [ih,List.getD_cons_succ]
      simp only [Nat.succ_lt_succ_iff,Nat.add_sub_add_right]

theorem rep_at (w : List Bool) (n : Nat) (t : Tape) (i : Nat) :
    rep w n t i = if i < w.length*n then w.getD (i%w.length) false else t (i-w.length*n) := by
  induction n generalizing i with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,pre_at,Nat.mul_succ]
    by_cases h : i < w.length
    · have h' : i < w.length*n+w.length := by omega
      simp only [ite_eq_left h,ite_eq_left h',Nat.mod_eq_of_lt h]
    · have e : (i-w.length)%w.length = i%w.length := by
        have hh : i-w.length+w.length = i := Nat.sub_add_cancel (by omega)
        calc
          (i-w.length)%w.length = (i-w.length+w.length)%w.length := (Nat.add_mod_right _ _).symm
          _ = i%w.length := congrArg (fun x => x%w.length) hh
      rw [ite_eq_right h,ih]
      by_cases h' : i-w.length < w.length*n
      · have hi : i < w.length*n+w.length := by omega
        simp only [ite_eq_left h',ite_eq_left hi,e]
      · have hi : ¬ i < w.length*n+w.length := by omega
        simp only [ite_eq_right h',ite_eq_right hi]
        congr 1; omega

theorem read_push (w : List Bool) (n : Nat) (t : Word) :
    read (push w n t) = rep w n (read t) := by
  funext i
  simp only [push,read,value,period,Nat.zero_add,rep_at]
  by_cases h : i < w.length*n
  · have hh : 1 ≤ w.length := by
      cases hz : w.length with
      | zero => simp [hz] at h
      | succ k => omega
    have he : max 1 w.length = w.length := by omega
    simp only [ite_eq_left h,he]
  · simp only [ite_eq_right h]

def matchSeg (s t : Seg) (n : Nat) : Bool :=
  (List.range (min n (period s*period t))).all (fun i => value s i == value t i)

theorem period_pos (s : Seg) : 0 < period s := by unfold period; omega
theorem value_mod (s : Seg) (i p : Nat) (h : period s ∣ p) :
    value s (i%p) = value s i := by
  unfold value
  rw [Nat.add_mod s.phase (i%p),Nat.mod_mod_of_dvd i h,← Nat.add_mod]
theorem matchSeg_sound {s t : Seg} {n i : Nat} (h : matchSeg s t n = true) (hi : i<n) :
    value s i = value t i := by
  let p := period s*period t
  have hp : 0<p := Nat.mul_pos (period_pos s) (period_pos t)
  have hm : i%p < min n p := by
    have h₁ := Nat.mod_le i p
    have h₂ := Nat.mod_lt i hp
    omega
  have hbit := (List.all_eq_true.mp h) (i%p) (List.mem_range.mpr hm)
  have he : value s (i%p) = value t (i%p) := by simpa using hbit
  rw [value_mod s i p (Nat.dvd_mul_right _ _),value_mod t i p (Nat.dvd_mul_left _ _)] at he
  exact he

def sameFuel : Nat → Word → Word → Bool
  | 0,_,_ => false
  | _+1,[],[] => true
  | f+1,s::xs,[] => matchSeg s zeroSeg s.len && sameFuel f xs []
  | f+1,[],t::ys => matchSeg zeroSeg t t.len && sameFuel f [] ys
  | f+1,s::xs,t::ys =>
    let n := min s.len t.len
    matchSeg s t n && sameFuel f (drop (s::xs) n) (drop (t::ys) n)
def same (a b : Word) : Bool := sameFuel (a.length+b.length+1) a b

theorem sameFuel_sound (f : Nat) (a b : Word) (h : sameFuel f a b = true) :
    read a = read b := by
  induction f generalizing a b with
  | zero => simp [sameFuel] at h
  | succ f ih =>
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons t ys =>
        simp only [sameFuel,Bool.and_eq_true] at h
        have ht := ih [] ys h.2
        funext i
        simp only [read]
        by_cases hi : i<t.len
        · have hv := matchSeg_sound h.1 hi
          have hz : value zeroSeg i = false := by
            change [false].getD ((0+i)%max 1 1) false = false
            simp only [Nat.zero_add,show max 1 1 = 1 by decide,Nat.mod_one,List.getD_cons_zero]
          rw [hz] at hv
          rw [ite_eq_left hi]; exact hv
        · rw [ite_eq_right hi]
          exact congrFun ht (i-t.len)
    | cons s xs =>
      cases b with
      | nil =>
        simp only [sameFuel,Bool.and_eq_true] at h
        have ht := ih xs [] h.2
        funext i
        simp only [read]
        by_cases hi : i<s.len
        · have hv := matchSeg_sound h.1 hi
          have hz : value zeroSeg i = false := by
            change [false].getD ((0+i)%max 1 1) false = false
            simp only [Nat.zero_add,show max 1 1 = 1 by decide,Nat.mod_one,List.getD_cons_zero]
          rw [hz] at hv
          rw [ite_eq_left hi]; exact hv
        · rw [ite_eq_right hi]
          exact congrFun ht (i-s.len)
      | cons t ys =>
        simp only [sameFuel,Bool.and_eq_true] at h
        let n := min s.len t.len
        have he := ih (drop (s::xs) n) (drop (t::ys) n) h.2
        funext i
        by_cases hi : i<n
        · have hs : i<s.len := by dsimp [n] at hi; omega
          have ht : i<t.len := by dsimp [n] at hi; omega
          simp only [read,ite_eq_left hs,ite_eq_left ht]
          exact matchSeg_sound h.1 hi
        · have hh := congrFun he (i-n)
          rw [read_drop,read_drop] at hh
          have hsum : n+(i-n)=i := by omega
          rw [hsum] at hh
          exact hh

theorem same_sound {a b : Word} (h : same a b = true) : read a = read b :=
  sameFuel_sound _ _ _ h

#print axioms read_push
#print axioms read_drop
#print axioms same_sound
end H215.Compressed
