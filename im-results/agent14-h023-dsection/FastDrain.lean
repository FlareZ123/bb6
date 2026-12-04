import ProtectedReset

namespace H023.Frontier

/-- The arithmetic clock of h ordinary counter rounds. -/
def roundCost (p h : Nat) : Nat := 9*h*h+(6*p+9)*h

/-- Arbitrary grouped counter reduction, with the protected-depth budget
    decreased by exactly the four cells consumed per round. -/
theorem safe_counter_consume (j p r h n : Nat)
    (hj : 2*h≤j) (hr : h≤r) :
    SafePath (counter j p (2*r+1)) (n+2*j+2)
      (roundCost p h)
      (counter (j-2*h) (p+3*h) (2*(r-h)+1)) (n+2*(j-2*h)+2) := by
  have hp := safe_counter_block h p (n+2*(j-2*h)+2)
    (alt (j-2*h)) (rep true (2*(r-h)) zero)
  have he : 2*h+(j-2*h)=j := by omega
  have hf : n+2*(j-2*h)+2+4*h=n+2*j+2 := by omega
  have hg : 2*h+1+2*(r-h)=2*r+1 := by omega
  have hi : 1+2*(r-h)=2*(r-h)+1 := by omega
  simpa only [roundCost,counter,alt,unary,pair_append,he,hf,rep_append,hg,
    ← rep_succ,hi] using hp

/-- The final even residue leaves two leading zeros. -/
theorem safe_counter_low_even (p r n : Nat) (hr : 0<r) :
    SafePath (counter 0 p (2*r+1)) (n+2) (6*p+10)
      (root (cons false (cons false (unary (p+1) (2*r-1))))) n := by
  let a := 2*r-2
  have he : 2*r+1=a+3 := by omega
  have hf : 2*r-1=a+1 := by omega
  have h1 := safe_triple p (n+2) (cons true zero) (rep true a zero)
  have h2 := safe_d11 zero (cons false (pair true false p (cons true (rep true a zero)))) true false n
  have h2' : SafePath (D (cons true zero) true (pair true false (p+1) (cons true (rep true a zero)))) (n+2) 4
      (D zero false (cons false (cons false (pair true false (p+1) (cons true (rep true a zero)))))) n := by
    simpa only [zero_cons,pair_succ,Bool.not_true] using h2
  have hpath := SafePath.join h1 h2'
  simpa only [counter,alt,unary,root,pair_zero,he,hf,rep_succ,
    show 6*p+6+4=6*p+10 by omega] using hpath

/-- The final odd residue reaches a plain unary root. -/
theorem safe_counter_low_odd (p r n : Nat) (hr : 0<r) :
    SafePath (counter 1 p (2*r+1)) (n+4) (6*p+18)
      (root (unary (p+3) (2*r-1))) n := by
  let a := 2*r-2
  have he : 2*r+1=a+3 := by omega
  have hf : 2*r-1=a+1 := by omega
  simpa only [counter,alt,unary,root,pair_succ,pair_zero,zero_cons,he,hf,rep_succ]
    using safe_counter_round p n zero (rep true a zero)

theorem safe_counter_reset_pos (j p n : Nat) :
    SafePath (counter (j+1) p 1) (n+2*(j+1)+2) (4*p+12)
      (counter j 1 (2*p+3)) (n+2*j+2) := by
  simpa only [counter,alt,pair_succ,show n+2*j+2+2=n+2*(j+1)+2 by omega]
    using safe_reset p (n+2*j+2) (alt j)

theorem safe_counter_reset_zero (p n : Nat) :
    SafePath (counter 0 p 1) (n+2) (4*p+12)
      (root (unary 1 (2*p+3))) n := by
  simpa only [counter,alt,pair_zero,zero_cons,root] using safe_reset p n zero

structure DrainResult where
  moves : Nat
  padded : Bool
  pairs : Nat
  ones : Nat
  resets : Nat
  deriving Repr, DecidableEq

def DrainResult.word (o : DrainResult) : Stream :=
  if o.padded then cons false (cons false (unary o.pairs o.ones))
  else unary o.pairs o.ones

/-- Exact guarded macro evaluation: one recursive call per complete
    reset, independent of the number of ordinary rounds in that reset. -/
def fastDrain (j p r : Nat) : DrainResult :=
  if h : 2*r<j then
    let p' := p+3*r
    let o := fastDrain (j-2*r-1) 1 (p'+1)
    {o with moves := roundCost p r + (4*p'+12) + o.moves, resets := o.resets+1}
  else if j=2*r then
    let p' := p+3*r
    ⟨roundCost p r + (4*p'+12),false,1,2*p'+3,0⟩
  else
    let h := j/2
    let p' := p+3*h
    if j%2=0 then
      ⟨roundCost p h+(6*p'+10),true,p'+1,2*(r-h)-1,0⟩
    else
      ⟨roundCost p h+(6*p'+18),false,p'+3,2*(r-h)-1,0⟩
termination_by j
decreasing_by omega

/-- Every arithmetic outcome has its exact source-level protected path.
    In particular not a single primitive halt is skipped by aggregation. -/
theorem fastDrain_safe (j p r n : Nat) :
    SafePath (counter j p (2*r+1)) (n+2*j+2)
      (fastDrain j p r).moves (root (fastDrain j p r).word) n := by
  induction j using Nat.strongRecOn generalizing p r with
  | ind j ih =>
    rw [fastDrain]
    split
    · rename_i h
      let a := j-2*r-1
      let b := p+3*r
      have ha : j-2*r=a+1 := by omega
      have ht := safe_counter_consume j p r r n (by omega) (by omega)
      have ht' : SafePath (counter j p (2*r+1)) (n+2*j+2)
          (roundCost p r) (counter (a+1) b 1) (n+2*(a+1)+2) := by
        simpa only [ha,Nat.sub_self,Nat.mul_zero,Nat.zero_add,b] using ht
      have hs := safe_counter_reset_pos a b n
      have hi := ih a (by omega) 1 (b+1)
      have he : 2*b+3=2*(b+1)+1 := by omega
      rw [he] at hs
      have hh := SafePath.join (SafePath.join ht' hs) hi
      simpa only [a,b,DrainResult.word] using hh
    · rename_i h
      split
      · rename_i he
        have ht := safe_counter_consume j p r r n (by omega) (by omega)
        have hz : j-2*r=0 := by omega
        have ht' : SafePath (counter j p (2*r+1)) (n+2*j+2)
            (roundCost p r) (counter 0 (p+3*r) 1) (n+2) := by
          simpa only [hz,Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using ht
        simpa only [DrainResult.word, Bool.false_eq_true, ite_false] using
          SafePath.join ht' (safe_counter_reset_zero (p+3*r) n)
      · rename_i hne
        let a := j/2
        let b := p+3*a
        let c := r-a
        have hc : 0<c := by omega
        have ht := safe_counter_consume j p r a n (by omega) (by omega)
        split
        · rename_i he
          have hz : j-2*a=0 := by omega
          have ht' : SafePath (counter j p (2*r+1)) (n+2*j+2)
              (roundCost p a) (counter 0 b (2*c+1)) (n+2) := by
            simpa only [hz,Nat.mul_zero,Nat.add_zero,b,c] using ht
          simpa only [a,b,c,DrainResult.word,ite_true] using
            SafePath.join ht' (safe_counter_low_even b c n hc)
        · rename_i he
          have hz : j-2*a=1 := by omega
          have ht' : SafePath (counter j p (2*r+1)) (n+2*j+2)
              (roundCost p a) (counter 1 b (2*c+1)) (n+4) := by
            simpa only [hz,show n+2*1+2=n+4 by omega,b,c] using ht
          simpa only [a,b,c,DrainResult.word,Bool.false_eq_true,ite_false] using
            SafePath.join ht' (safe_counter_low_odd b c n hc)

/-- The evaluator makes logarithmically many complete resets on every
    admissible input with at least one right alternating pair. -/
theorem fastDrain_reset_bound (j p r : Nat) (hp : 1≤p) :
    let e := (fastDrain j p r).resets
    0<e → (r+1)*3^(e-1)≤j := by
  induction j using Nat.strongRecOn generalizing p r with
  | ind j ih =>
    rw [fastDrain]
    split
    · rename_i h
      let a := j-2*r-1
      let b := p+3*r+1
      let e := (fastDrain a 1 b).resets
      change 0<e+1 → (r+1)*3^(e+1-1)≤j
      intro _
      by_cases he : e=0
      · simp [he]; omega
      · have hb := ih a (by omega) 1 b (by omega) (by omega : 0<e)
        have hmul : 3*(r+1)≤b+1 := by omega
        have hle := Nat.mul_le_mul_right (3^(e-1)) hmul
        have hpow : 3^e=3*3^(e-1) := by
          rw [show e=e-1+1 by omega,Nat.pow_succ]
          rw [show e-1+1-1=e-1 by omega,Nat.mul_comm]
        rw [show e+1-1=e by omega,hpow,←Nat.mul_assoc,Nat.mul_comm (r+1) 3]
        exact Nat.le_trans hle (Nat.le_trans hb (by omega))
    · split <;> try simp
      split <;> simp

#print axioms fastDrain_safe
#print axioms fastDrain_reset_bound
end H023.Frontier
