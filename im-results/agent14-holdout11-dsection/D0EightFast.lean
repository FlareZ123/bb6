import D0CertifiedParser
namespace BB6.Agent14Holdout11

/-- Closed affine iterate of x ↦ 1024*x+a. -/
def geom1024 (n : Nat) : Nat := (1024^n-1)/1023

theorem pow1024_mod (n : Nat) : 1024^n%1023=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem geom1024_succ (n : Nat) : geom1024 (n+1)=1024*geom1024 n+1 := by
  have h := pow1024_mod n
  have hpos : 0<1024^n := Nat.pow_pos (by decide)
  unfold geom1024
  rw [Nat.pow_succ]
  omega

def repeat1024 (n a x : Nat) : Nat := 1024^n*x+a*geom1024 n

theorem repeat1024_succ (n a x : Nat) : repeat1024 (n+1) a x=1024*repeat1024 n a x+a := by
  unfold repeat1024
  rw [Nat.pow_succ,geom1024_succ,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have h1 : 1024^n*1024*x=1024*(1024^n*x) := by ac_rfl
  have h2 : a*(1024*geom1024 n)=1024*(a*geom1024 n) := by ac_rfl
  rw [h1,h2]
  omega

theorem repeatInputOdd (n s : Nat) (h : s%2=1) : repeat1024 n 255 s%2=1 := by
  cases n with
  | zero => simpa [repeat1024,geom1024] using h
  | succ n => rw [repeat1024_succ]; omega

/-- Arbitrarily long stable 8/00 prefix, with closed affine input and
    output. No recursive traversal of the individual blocks is needed
    to evaluate the certified result. -/
theorem augEightNormal {s c x : Nat} (n : Nat) (hs : s%2=1) (h : AugNormal s c x) :
    AugNormal (repeat1024 n 255 s) (c+106*n) (repeat1024 n 975 x) := by
  induction n with
  | zero => simpa [repeat1024,geom1024] using h
  | succ n ih =>
    have g := augTwoNormal 1 (oddPositive _ (repeatInputOdd n s hs)) ih
    rw [repeat1024_succ,repeat1024_succ]
    have hi : pre (6*1+2) (4*repeat1024 n 255 s)=1024*repeat1024 n 255 s+255 := by simp [pre]; omega
    have ho : push111100 1 (16*repeat1024 n 975 x+15)=1024*repeat1024 n 975 x+975 := by simp [push111100]; omega
    rw [hi,ho] at g
    rwa [show c+106*n+34*1+72=c+106*(n+1) by omega] at g

theorem augEightTerminal {s c x : Nat} (n : Nat) (hs : s%2=1) (h : AugTerminal s c x) :
    AugTerminal (repeat1024 n 255 s) (c+68*n) (repeat1024 n 1020 x) := by
  induction n with
  | zero => simpa [repeat1024,geom1024] using h
  | succ n ih =>
    have g := augTwoTerminal 1 (oddPositive _ (repeatInputOdd n s hs)) ih
    rw [repeat1024_succ,repeat1024_succ]
    have hi : pre (6*1+2) (4*repeat1024 n 255 s)=1024*repeat1024 n 255 s+255 := by simp [pre]; omega
    have ho : flushOut 1 (repeat1024 n 1020 x)=1024*repeat1024 n 1020 x+1020 := by simp [flushOut,push111100]; omega
    rw [hi,ho] at g
    rwa [show c+68*n+34*1+34=c+68*(n+1) by omega] at g

/-- A cheap numerical guess of the number of initial eight-blocks.
    Its correctness is not trusted: capCast verifies reconstruction. -/
def eightGuess (s : Nat) : Nat :=
  let k := (s.log2+10)/10
  let z := s ^^^ (255*geom1024 k)
  let j := if z=0 then k else min k ((Nat.log2 (z &&& (2^(z.log2+1)-z)))/10)
  if s >>> (10*j)=0 then j-1 else j

/-- This acceleration handles only a leading augmented eight-prefix;
    all other cases retain the complete fallback parser. -/
def parseCapFast (fuel s : Nat) : Option (CapResult true s) :=
  let n := eightGuess s
  let t := s >>> (10*n)
  if hs : n>0 ∧ t%2=1 then
    let accelerated := do
      let q ← parseCap fuel true t
      match q with
      | ⟨false,_,_,h⟩ => capCast s (an (augEightNormal n hs.2 h))
      | ⟨true,_,_,h⟩ => capCast s (at' (augEightTerminal n hs.2 h))
    match accelerated with
    | some q => some q
    | none => parseCap fuel true s
  else parseCap fuel true s

#print axioms augEightNormal
#print axioms augEightTerminal
#print axioms parseCapFast
end BB6.Agent14Holdout11
