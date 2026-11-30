import OddRepeat

namespace Agent22.G16
open Agent27.G16

/-- Reconstruct the output of a state larger by 5*h using only the lower
state's output signal. The new gap in units of five is the binary carry. -/
def liftOne (h : Nat) : Signal → Nat × Signal
  | .quiet => (h,.quiet)
  | .carry c =>
    let k := (h+1)/2
    if (h+1)%2=0 then (k,.add (c+4+5*(h-k)))
    else (k,.carry (c+5*(h-k)))
  | .add a =>
    let k := h/2
    if h%2=0 then (k,.add (a+5*(h-k)))
    else (k,.carry (a+5*(h-k)-4))

theorem lift_one_certificate (x h : Nat) (e : Signal) (hx : 2≤x) :
    let lo := ordinary x e
    let z := liftOne h lo.2
    ordinary (x+5*h) e = (lo.1+5*z.1,z.2) := by
  cases e with
  | quiet => simp [ordinary,liftOne]
  | add a => simp [ordinary,liftOne]; omega
  | carry c =>
    by_cases hl : (x+c-2)%2=0 <;>
      by_cases hu : (x+5*h+c-2)%2=0
    · have hh : (h+1)%2≠0 := by omega
      simp [ordinary,liftOne,hl,hu,hh] <;> omega
    · have hh : (h+1)%2=0 := by omega
      simp [ordinary,liftOne,hl,hu,hh] <;> omega
    · have hh : h%2≠0 := by omega
      simp [ordinary,liftOne,hl,hu,hh] <;> omega
    · have hh : h%2=0 := by omega
      simp [ordinary,liftOne,hl,hu,hh] <;> omega

def liftWord (h : Nat) : List Signal → Nat × List Signal
  | [] => (h,[])
  | e::w =>
    let z := liftOne h e
    let r := liftWord z.1 w
    (r.1,z.2::r.2)

theorem lift_word_certificate (x h : Nat) (w : List Signal) (hx : 2≤x) :
    let lo := runOrd x w
    let z := liftWord h lo.2
    runOrd (x+5*h) w = (lo.1+5*z.1,z.2) := by
  induction w generalizing x h with
  | nil => rfl
  | cons e w ih =>
    have h1 := lift_one_certificate x h e hx
    have h2 := ih (ordinary x e).1 (liftOne h (ordinary x e).2).1
      (ordinary_ge_two x e hx)
    simp only [runOrd,liftWord]
    rw [h1]
    simp only [Prod.fst,Prod.snd]
    rw [h2]

/-- Carry signals are binary 1, passive add signals binary 0. Quiet
signals have no bit. Chronological order is least significant bit first. -/
def activeCount : List Signal → Nat
  | [] => 0
  | .quiet::w => activeCount w
  | _::w => 1+activeCount w

def activeBits : List Signal → Nat
  | [] => 0
  | .quiet::w => activeBits w
  | .add _::w => 2*activeBits w
  | .carry _::w => 1+2*activeBits w

theorem active_bits_bound (w : List Signal) :
    activeBits w < 2^activeCount w := by
  induction w with
  | nil => decide
  | cons e w ih =>
    cases e with
    | quiet => exact ih
    | add a =>
      simp only [activeBits,activeCount,Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm _ 2]
      omega
    | carry c =>
      simp only [activeBits,activeCount,Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm _ 2]
      omega

theorem lift_count_certificate (h : Nat) (w : List Signal) :
    activeCount (liftWord h w).2 = activeCount w := by
  induction w generalizing h with
  | nil => rfl
  | cons e w ih =>
    cases e with
    | quiet => simpa [liftWord,liftOne,activeCount] using ih h
    | add a =>
      by_cases he : h%2=0 <;>
        simp [liftWord,liftOne,activeCount,he,ih]
    | carry c =>
      by_cases he : (h+1)%2=0 <;>
        simp [liftWord,liftOne,activeCount,he,ih]

theorem lift_bits_certificate (h : Nat) (w : List Signal) :
    h+activeBits w =
      activeBits (liftWord h w).2+2^activeCount w*(liftWord h w).1 := by
  induction w generalizing h with
  | nil => simp [liftWord,activeBits,activeCount]
  | cons e w ih =>
    cases e with
    | quiet => simpa [liftWord,liftOne,activeBits,activeCount] using ih h
    | add a =>
      have hi := ih (h/2)
      by_cases he : h%2=0 <;>
        simp only [liftWord,liftOne,he,if_true,if_false,activeBits,activeCount,
          Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm (2^activeCount w) 2,Nat.mul_assoc] <;>
        omega
    | carry c =>
      have hi := ih ((h+1)/2)
      by_cases he : (h+1)%2=0 <;>
        simp only [liftWord,liftOne,he,if_true,if_false,activeBits,activeCount,
          Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm (2^activeCount w) 2,Nat.mul_assoc] <;>
        omega

theorem lift_bits_bound_certificate (h : Nat) (w : List Signal) :
    activeBits (liftWord h w).2 < 2^activeCount w := by
  simpa only [lift_count_certificate] using active_bits_bound (liftWord h w).2

end Agent22.G16

#print axioms Agent22.G16.lift_one_certificate
#print axioms Agent22.G16.lift_word_certificate
#print axioms Agent22.G16.lift_count_certificate
#print axioms Agent22.G16.lift_bits_certificate
#print axioms Agent22.G16.lift_bits_bound_certificate
