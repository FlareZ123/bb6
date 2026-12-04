import Init
namespace H215

inductive Q where | A | B | C | D | E | F deriving DecidableEq, Repr
open Q
abbrev Tape := Nat → Bool
def blank : Tape := fun _ => false
def cons (b : Bool) (t : Tape) : Tape
  | 0 => b
  | n+1 => t n
def tail (t : Tape) : Tape := fun n => t (n+1)
def pre (bits : List Bool) (t : Tape) : Tape := bits.foldr cons t
def rep (bits : List Bool) : Nat → Tape → Tape
  | 0, t => t
  | n+1, t => pre bits (rep bits n t)
structure Config where
  q : Q
  l : Tape
  r : Tape
-- r includes the scanned symbol.
def moveR (q : Q) (b : Bool) (l r : Tape) : Config := ⟨q, cons b l, tail r⟩
def moveL (q : Q) (b : Bool) (l r : Tape) : Config := ⟨q, tail l, cons (l 0) (cons b (tail r))⟩
-- 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA
def step (c : Config) : Option Config :=
  match c.q, c.r 0 with
  | A,false => some (moveR B true c.l c.r)
  | A,true => none
  | B,false => some (moveR C true c.l c.r)
  | B,true => some (moveL D false c.l c.r)
  | C,false => some (moveL B false c.l c.r)
  | C,true => some (moveR E false c.l c.r)
  | D,false => some (moveL B true c.l c.r)
  | D,true => some (moveL C true c.l c.r)
  | E,false => some (moveR D true c.l c.r)
  | E,true => some (moveR F true c.l c.r)
  | F,false => some (moveR D true c.l c.r)
  | F,true => some (moveR A true c.l c.r)
def run : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step c).bind (run n)
def A0 (l r : Tape) : Config := ⟨A,l,cons false r⟩
def B1 (l r : Tape) : Config := ⟨B,l,cons true r⟩
def C1 (l r : Tape) : Config := ⟨C,l,cons true r⟩

theorem run_add (a b : Nat) (c : Config) :
  run (a+b) c = (run a c).bind (run b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases h : step c with
    | none => rfl
    | some c' => exact ih c'
theorem chain {a b : Nat} {c d e : Config}
  (h₁ : run a c = some d) (h₂ : run b d = some e) : run (a+b) c = some e := by
  rw [run_add,h₁]
  exact h₂

abbrev P := rep [false,true]
abbrev V := rep [true,false]
abbrev J := rep [true,true,true]
abbrev Z := rep [true,false,true]
abbrev S := rep [true,true,false,true,true,false]
abbrev K := pre [false,true,false,true]

theorem entry (l : Tape) :
 run 10 (A0 (pre [true,true] l) (cons true blank)) = some (B1 l (K blank)) := rfl
theorem b_pair (l r : Tape) :
 run 2 (B1 (pre [false,true] l) r) = some (B1 l (pre [true,false] r)) := rfl
theorem b_to_c (l r : Tape) :
 run 2 (B1 (pre [true,true] l) r) = some (C1 l (pre [true,false] r)) := rfl
theorem c_pair (l r : Tape) :
 run 4 (C1 l (pre [true,false,true] r)) = some (C1 (pre [true,false] l) (cons true r)) := rfl
theorem c_back (l r : Tape) :
 run 7 (C1 (cons true l) (pre [true,false,false] r)) = some (B1 l (K r)) := rfl
theorem a_pair (l r : Tape) :
 run 14 (A0 (pre [true,true] l) (pre [true,true,false,true,true,false] r)) =
   some (A0 (pre [true,true,false,true,false,true,false,true] l) r) := rfl

theorem rep_snoc (w : List Bool) (k : Nat) (r : Tape) :
    rep w k (pre w r) = rep w (k+1) r := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep,ih]

theorem b_sweep (k : Nat) (l r : Tape) :
  run (2*k) (B1 (P k l) r) = some (B1 l (V k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2*k) 2]
    have h := chain (b_pair (P k l) r) (ih (pre [true,false] r))
    have hh := rep_snoc [true,false] k r
    change V k (pre [true,false] r) = V (k+1) r at hh
    rw [hh] at h
    exact h

theorem c_sweep (k : Nat) (l r : Tape) :
  run (4*k) (C1 l (pre [true] (P k r))) =
      some (C1 (V k l) (cons true r)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (4*k) 4]
    have h := chain (c_pair l (P k r)) (ih (pre [true,false] l))
    have hh := rep_snoc [true,false] k l
    change V k (pre [true,false] l) = V (k+1) l at hh
    rw [hh] at h
    exact h

theorem v_cons (k : Nat) (l : Tape) :
  V k (cons true l) = cons true (P k l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cons true (cons false (V k (cons true l))) = cons true (cons false (cons true (P k l)))
    rw [ih]

theorem drain_align (k : Nat) (r : Tape) : pre [true,false] (V k (K r)) =
    pre [true] (P k (pre [false,false,true,false,true] r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cons true (cons false (pre [true,false] (V k (K r)))) =
      cons true (cons false (pre [true] (P k (pre [false,false,true,false,true] r))))
    rw [ih]

theorem drain (k : Nat) (l r : Tape) :
  run (6*k+9) (B1 (P k (J 1 l)) (K r)) =
      some (B1 (P k l) (K (Z 1 r))) := by
  have h₁ := b_sweep k (J 1 l) (K r)
  have h₂ := b_to_c (cons true l) (V k (K r))
  have h₃ := c_sweep k (cons true l) (pre [false,false,true,false,true] r)
  -- Right after the B-to-C step is 10 (10)^k 0101 = 1 (01)^k 00101.
  have he := drain_align k r
  rw [he] at h₂
  have h₄ := c_back (P k l) (Z 1 r)
  rw [v_cons] at h₃
  have h := chain (chain (chain h₁ h₂) h₃) h₄
  have hc : 2*k+2+4*k+7 = 6*k+9 := by omega
  rw [hc] at h
  exact h

theorem drain_iter (k j : Nat) (l r : Tape) :
  run ((6*k+9)*j) (B1 (P k (J j l)) (K r)) =
      some (B1 (P k l) (K (Z j r))) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm ((6*k+9)*j) (6*k+9)]
    have h := chain (drain k (J j l) r) (ih (Z 1 r))
    have hh := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hh
    rw [hh] at h
    exact h

theorem rep_add (w : List Bool) (a b : Nat) (r : Tape) :
    rep w a (rep w b r) = rep w (a+b) r := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih]

theorem a_sweep (k j : Nat) (l r : Tape) :
  run (14*j) (A0 (pre [true,true] (P k l)) (S j r)) =
    some (A0 (pre [true,true] (P (k+3*j) l)) r) := by
  induction j generalizing k with
  | zero => simp [run,rep]
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm (14*j) 14]
    have h₁ := a_pair (P k l) (S j r)
    have hP : P 3 (P k l) = P (k+3) l := by
      have hh := rep_add [false,true] 3 k l
      change P 3 (P k l) = P (3+k) l at hh
      simpa only [Nat.add_comm] using hh
    change run 14 (A0 (pre [true,true] (P k l)) (S (j+1) r)) =
      some (A0 (pre [true,true] (P 3 (P k l))) (S j r)) at h₁
    rw [hP] at h₁
    have h := chain h₁ (ih (k+3))
    have hn : k+3+3*j = k+3*(j+1) := by omega
    rw [hn] at h
    exact h

theorem edge_drain (k j : Nat) (l : Tape) :
  run (10+(6*k+9)*j) (A0 (pre [true,true] (P k (J j l))) (cons true blank)) =
      some (B1 (P k l) (K (Z j blank))) :=
  chain (entry _) (drain_iter k j l blank)

#print axioms drain_iter
#print axioms a_sweep
#print axioms edge_drain

def C0 (l r : Tape) : Config := ⟨C,l,cons false r⟩
def D0 (l r : Tape) : Config := ⟨D,l,cons false r⟩

theorem d_pair (l r : Tape) :
  run 2 (D0 (pre [true,false] l) r) = some (D0 l (pre [false,true] r)) := rfl
theorem d_sweep (k : Nat) (l r : Tape) :
  run (2*k) (D0 (V k l) r) = some (D0 l (P k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2*k) 2]
    have h := chain (d_pair (V k l) r) (ih (pre [false,true] r))
    have hh := rep_snoc [false,true] k r
    change P k (pre [false,true] r) = P (k+1) r at hh
    rw [hh] at h
    exact h

theorem c1_c0 (l r : Tape) :
  run 6 (C1 l (pre [true,false,false] r)) = some (C0 l (Z 1 r)) := rfl
theorem c0_d0 (l r : Tape) :
  run 2 (C0 (V 1 l) r) = some (D0 l (pre [false,false] r)) := rfl
theorem d0_b1 (l r : Tape) :
  run 1 (D0 (cons true l) r) = some (B1 l (cons true r)) := rfl
theorem c0_c1_triple (l r : Tape) :
  run 3 (C0 (J 1 l) r) = some (C1 l (pre [true,false,false] r)) := rfl
theorem c0_c1_general (k : Nat) (l r : Tape) :
  run (2*k+3) (C0 (V k (J 1 l)) r) =
    some (C1 l (cons true (P k (pre [false,false] r)))) := by
  cases k with
  | zero => exact c0_c1_triple l r
  | succ k =>
    have h₁ := c0_d0 (V k (J 1 l)) r
    have h₂ := d_sweep k (J 1 l) (pre [false,false] r)
    have h₃ := d0_b1 (pre [true,true] l) (P k (pre [false,false] r))
    have h₄ := b_to_c l (cons true (P k (pre [false,false] r)))
    have h := chain (chain (chain h₁ h₂) h₃) h₄
    have ht : 2+2*k+1+2 = 2*(k+1)+3 := by omega
    rw [ht] at h
    exact h

theorem c0_drain (k : Nat) (l r : Tape) :
  run (6*k+9) (C0 (V k (J 1 l)) r) =
    some (C0 (V k l) (Z 1 r)) := by
  have h₁ := c0_c1_general k l r
  have h₂ := c_sweep k l (pre [false,false] r)
  have h₃ := c1_c0 (V k l) r
  have h := chain (chain h₁ h₂) h₃
  have ht : 2*k+3+4*k+6 = 6*k+9 := by omega
  rw [ht] at h
  exact h

theorem c0_drain_iter (k j : Nat) (l r : Tape) :
  run ((6*k+9)*j) (C0 (V k (J j l)) r) =
    some (C0 (V k l) (Z j r)) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm ((6*k+9)*j) (6*k+9)]
    have h := chain (c0_drain k (J j l) r) (ih (Z 1 r))
    have hh := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hh
    rw [hh] at h
    exact h

theorem c1_drain (k : Nat) (l r : Tape) :
  run (6*k+9) (C1 (V k (J 1 l)) (pre [true,false,false] r)) =
    some (C1 (V k l) (pre [true,false,false] (Z 1 r))) := by
  have h₁ := c1_c0 (V k (J 1 l)) r
  have h₂ := c0_c1_general k l (Z 1 r)
  have h₃ := c_sweep k l (pre [false,false] (Z 1 r))
  have h := chain (chain h₁ h₂) h₃
  have ht : 6+(2*k+3)+4*k = 6*k+9 := by omega
  rw [ht] at h
  exact h

theorem Vadd (a b : Nat) (r : Tape) : V a (V b r) = V (a+b) r :=
  rep_add [true,false] a b r
theorem Padd (a b : Nat) (r : Tape) : P a (P b r) = P (a+b) r :=
  rep_add [false,true] a b r

theorem b_align (k a : Nat) (r : Tape) :
  pre [true,false] (V k (V a (cons false r))) =
    cons true (P (k+a) (pre [false,false] r)) := by
  rw [Vadd]
  have h := v_cons (k+a) (pre [false,false] r)
  -- V^{k+a+1} 0r = 1 (01)^{k+a} 00r.
  induction k+a with
  | zero => rfl
  | succ n ih =>
    change cons true (cons false (pre [true,false] (V n (cons false r)))) =
      cons true (cons false (cons true (P n (pre [false,false] r))))
    rw [ih]

theorem b_return (k a : Nat) (l r : Tape) :
  run (2*a+7) (C1 (V (k+a) (cons true l)) (pre [true,false,false] r)) =
    some (B1 (P k l) (V a (cons false (Z 1 r)))) := by
  cases a with
  | zero =>
    rw [Nat.add_zero,v_cons]
    exact c_back (P k l) r
  | succ a =>
    have hn : k+(a+1) = (a+1)+k := by omega
    rw [hn, ← Vadd]
    have h₁ := c1_c0 (V (a+1) (V k (cons true l))) r
    have h₂ := c0_d0 (V a (V k (cons true l))) (Z 1 r)
    have h₃ := d_sweep a (V k (cons true l)) (pre [false,false] (Z 1 r))
    have h₄ := d0_b1 (P k l) (P a (pre [false,false] (Z 1 r)))
    rw [← v_cons k l] at h₄
    have h := chain (chain (chain h₁ h₂) h₃) h₄
    have ht : 6+2+2*a+1 = 2*(a+1)+7 := by omega
    rw [ht] at h
    have he : cons true (P a (pre [false,false] (Z 1 r))) =
        V (a+1) (cons false (Z 1 r)) := by
      simpa only [Nat.zero_add, V, rep] using (b_align 0 a (Z 1 r)).symm
    rw [he] at h
    exact h

/-- Two-sided alternating corridor; no bound on either side or either tail. -/
theorem b_drain_general (k a : Nat) (l r : Tape) :
  run (6*(k+a)+9) (B1 (P k (J 1 l)) (V a (cons false r))) =
    some (B1 (P k l) (V a (cons false (Z 1 r)))) := by
  have h₁ := b_sweep k (J 1 l) (V a (cons false r))
  have h₂ := b_to_c (cons true l) (V k (V a (cons false r)))
  rw [b_align] at h₂
  have h₃ := c_sweep (k+a) (cons true l) (pre [false,false] r)
  have h₄ := b_return k a l r
  have h := chain (chain (chain h₁ h₂) h₃) h₄
  have ht : 2*k+2+4*(k+a)+(2*a+7) = 6*(k+a)+9 := by omega
  rw [ht] at h
  exact h

theorem b_drain_general_iter (k a j : Nat) (l r : Tape) :
  run ((6*(k+a)+9)*j) (B1 (P k (J j l)) (V a (cons false r))) =
    some (B1 (P k l) (V a (cons false (Z j r)))) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm ((6*(k+a)+9)*j) (6*(k+a)+9)]
    have h := chain (b_drain_general k a (J j l) r) (ih (Z 1 r))
    have hh := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hh
    rw [hh] at h
    exact h

#print axioms b_drain_general_iter
#print axioms c0_drain_iter
#print axioms c1_drain

theorem alignV (a : Nat) (r : Tape) :
  V (a+1) (cons false r) = cons true (P a (pre [false,false] r)) := by
  simpa only [V, rep, Nat.zero_add] using b_align 0 a r

theorem c1_drain_general (k a : Nat) (l r : Tape) :
  run (6*(k+a)+9) (C1 (V k (J 1 l)) (V (a+1) (cons false r))) =
    some (C1 (V k l) (V (a+1) (cons false (Z 1 r)))) := by
  rw [alignV]
  have h₁ := c_sweep a (V k (J 1 l)) (pre [false,false] r)
  rw [Vadd, Nat.add_comm a k] at h₁
  have h₂ := c1_c0 (V (k+a) (J 1 l)) r
  have h₃ := c0_c1_general (k+a) l (Z 1 r)
  rw [← Padd] at h₃
  have h₄ := c_sweep k l (P a (pre [false,false] (Z 1 r)))
  have h := chain (chain (chain h₁ h₂) h₃) h₄
  have ht : 4*a+6+(2*(k+a)+3)+4*k = 6*(k+a)+9 := by omega
  rw [ht] at h
  rw [alignV]
  exact h

theorem d0_drain_general (k a : Nat) (l r : Tape) :
  run (6*(k+a)+15) (D0 (V k (J 1 l)) (P a (pre [false,false] r))) =
    some (D0 (V k l) (P a (pre [false,false] (Z 1 r)))) := by
  have h₁ := d_sweep k (J 1 l) (P a (pre [false,false] r))
  rw [Padd] at h₁
  have h₂ := d0_b1 (pre [true,true] l) (P (k+a) (pre [false,false] r))
  have h₃ := b_to_c l (cons true (P (k+a) (pre [false,false] r)))
  change run 2 (B1 (pre [true,true] l) (cons true (P (k+a) (pre [false,false] r)))) =
    some (C1 l (cons true (P (k+a+1) (pre [false,false] r)))) at h₃
  have h₄ := c_sweep (k+a+1) l (pre [false,false] r)
  have he : V (k+a+1) l = V 1 (V a (V k l)) := by
    rw [Vadd,Vadd]
    congr 1
    omega
  rw [he] at h₄
  have h₅ := c1_c0 (V 1 (V a (V k l))) r
  have h₆ := c0_d0 (V a (V k l)) (Z 1 r)
  have h₇ := d_sweep a (V k l) (pre [false,false] (Z 1 r))
  have h := chain (chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆) h₇
  have ht : 2*k+1+2+4*(k+a+1)+6+2+2*a = 6*(k+a)+15 := by omega
  rw [ht] at h
  exact h

theorem c1_drain_general_iter (k a j : Nat) (l r : Tape) :
  run ((6*(k+a)+9)*j) (C1 (V k (J j l)) (V (a+1) (cons false r))) =
    some (C1 (V k l) (V (a+1) (cons false (Z j r)))) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm ((6*(k+a)+9)*j) (6*(k+a)+9)]
    have h := chain (c1_drain_general k a (J j l) r) (ih (Z 1 r))
    have hh := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hh
    rw [hh] at h
    exact h

theorem d0_drain_general_iter (k a j : Nat) (l r : Tape) :
  run ((6*(k+a)+15)*j) (D0 (V k (J j l)) (P a (pre [false,false] r))) =
    some (D0 (V k l) (P a (pre [false,false] (Z j r)))) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm ((6*(k+a)+15)*j) (6*(k+a)+15)]
    have h := chain (d0_drain_general k a (J j l) r) (ih (Z 1 r))
    have hh := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hh
    rw [hh] at h
    exact h

#print axioms c1_drain_general_iter
#print axioms d0_drain_general_iter

def B0 (l r : Tape) : Config := ⟨B,l,cons false r⟩
abbrev Ones := rep [true]
abbrev ZZ := pre [false,false]

theorem b1_b0_00 (l r : Tape) :
  run 2 (B1 (ZZ l) r) = some (B0 l (V 1 r)) := rfl
theorem b0_c1_10 (l r : Tape) :
  run 1 (B0 l (V 1 r)) = some (C1 (cons true l) (cons false r)) := rfl
theorem c1_skip010 (l r : Tape) :
  run 3 (C1 l (pre [false,true,false] r)) =
    some (C1 (cons false l) (V 1 r)) := rfl

theorem alternating_return_left (k : Nat) (l : Tape) :
  V (k+1) (P 1 l) = cons true (P k (ZZ (cons true l))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cons true (cons false (V (k+1) (P 1 l))) =
      cons true (cons false (cons true (P k (ZZ (cons true l)))))
    rw [ih]

/-- Dominant double-zero-defect shuttle: four alternating cells become
    one unary cell, and a triple moves into the right-hand accumulator. -/
theorem defect_drain (k : Nat) (l r : Tape) :
  run (6*k+21) (B1 (P (k+2) (ZZ l)) (K r)) =
    some (B1 (P k (ZZ (cons true l))) (K (Z 1 r))) := by
  have h₁ := b_sweep (k+2) (ZZ l) (K r)
  have h₂ := b1_b0_00 l (V (k+2) (K r))
  have h₃ := b0_c1_10 l (V (k+2) (K r))
  have h₄ := c1_skip010 (cons true l) (V (k+1) (K r))
  have he := drain_align (k+1) r
  change V (k+2) (K r) = pre [true] (P (k+1) (pre [false,false,true,false,true] r)) at he
  change run 3 (C1 (cons true l) (cons false (V (k+2) (K r)))) =
    some (C1 (P 1 l) (V (k+2) (K r))) at h₄
  have hpre := chain (chain (chain h₁ h₂) h₃) h₄
  rw [he] at hpre
  have h₅ := c_sweep (k+1) (P 1 l) (pre [false,false,true,false,true] r)
  rw [alternating_return_left] at h₅
  have h₆ := c_back (P k (ZZ (cons true l))) (Z 1 r)
  have h := chain (chain hpre h₅) h₆
  have ht : 2*(k+2)+2+1+3+4*(k+1)+7 = 6*k+21 := by omega
  rw [ht] at h
  exact h

theorem defect_drain_iter (k j : Nat) (l r : Tape) :
  run (j*(6*k+6*j+15)) (B1 (P (k+2*j) (ZZ l)) (K r)) =
    some (B1 (P k (ZZ (Ones j l))) (K (Z j r))) := by
  induction j generalizing l r with
  | zero => simp [run,rep]
  | succ j ih =>
    have hn : k+2*(j+1) = (k+2*j)+2 := by omega
    rw [hn]
    have h := chain (defect_drain (k+2*j) l r) (ih (cons true l) (Z 1 r))
    have hL := rep_snoc [true] j l
    change Ones j (cons true l) = Ones (j+1) l at hL
    have hR := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hR
    rw [hL,hR] at h
    have ht : (6*(k+2*j)+21)+j*(6*k+6*j+15) =
      (j+1)*(6*k+6*(j+1)+15) := by
      simp only [Nat.mul_add, Nat.mul_succ, Nat.succ_mul]
      omega
    rw [ht] at h
    exact h

#print axioms defect_drain_iter

end H215
