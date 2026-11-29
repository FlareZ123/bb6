import Holdout11
namespace BB6.Agent14Holdout11

/-- Prepend n one bits at the low end of a stack. -/
def pre : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => 2*pre n a+1

theorem pre_add (n m a : Nat) : pre (n+m) a = pre n (pre m a) := by
  induction n with
  | zero => simp [pre]
  | succ n ih => rw [show n+1+m=(n+m)+1 by omega,pre,pre,ih]

theorem pre_two (n a : Nat) : pre (n+2) a = 4*pre n a+3 := by
  simp only [pre]; omega

theorem pre_three (n a : Nat) : pre (n+3) a = 8*pre n a+7 := by
  simp only [pre]; omega

theorem bPump (m a b : Nat) : nrun (2*m) ⟨1,pre (2*m) a,4*b+1⟩ = some ⟨1,a,4*(4^m*b)+1⟩ := by
  induction m generalizing b with
  | zero => simp [pre,nrun]
  | succ m ih =>
    rw [show 2*(m+1)=2+2*m by omega, show 2+2*m=2*m+2 by omega, pre_two]
    rw [show 2*m+2=2+2*m by omega,nrun_add]
    have h := bOdd3 (pre (2*m) a) b
    simp only [Nat.one_mul,Nat.add_zero] at h
    rw [h,Option.bind_some,show 16*b+1=4*(4*b)+1 by omega,ih]
    simp only [Nat.pow_succ,Nat.mul_assoc]

theorem dPump (n a b : Nat) : nrun (n+1) ⟨3,pre n (2*a),2*b+1⟩ = some ⟨3,a,2*pre (n+1) b⟩ := by
  induction n generalizing b with
  | zero =>
    simp only [pre, Nat.zero_add]
    have h := dOne_run (2*a) b
    have h1 : 2*a/2=a := by omega
    have h2 : 2*a%2=0 := by omega
    rw [h1,h2] at h
    simpa [show 2*(2*b+1)=4*b+2 by omega] using h
  | succ n ih =>
    rw [show n+1+1=1+(n+1) by omega,nrun_add,pre]
    have h := dOne_run (2*pre n (2*a)+1) b
    have h1 : (2*pre n (2*a)+1)/2=pre n (2*a) := by omega
    have h2 : (2*pre n (2*a)+1)%2=1 := by omega
    rw [h1,h2] at h
    rw [h,Option.bind_some,show 4*b+2+1=2*pre 1 b+1 by simp [pre]; omega,ih]
    rw [←pre_add]
    rw [show 1+(n+1)=n+1+1 by omega]

/-- D, scan zero. A pair of stacks uses the cells strictly left and right. -/
def d0 (l r : Nat) : N := ⟨3,l,2*r⟩

theorem d0Triple (a b : Nat) : nrun 7 (d0 a (8*b+7)) = some (d0 (8*a+3) b) := by
  unfold d0
  have h := dTriple a b
  simp only [Nat.one_mul,Nat.add_zero] at h
  rwa [show 2*(8*b+7)=16*b+14 by omega]

theorem d0Single (a b : Nat) : nrun 8 (d0 a (4*b+1)) = some (d0 (4*a+3) b) := by
  unfold d0
  rw [show (8:Nat)=6+2 by decide, nrun_add,show 2*(4*b+1)=8*b+2 by omega]
  have h := dSingle a b
  simp only [Nat.one_mul,Nat.add_zero] at h
  rw [h,Option.bind_some]
  have g := bZero a (2*b)
  simpa [show 4*(2*b)=8*b by omega] using g

theorem d0Hazard (a b : Nat) : nrun 5 (d0 a (16*b+11)) = none := by
  unfold d0
  rw [show 2*(16*b+11)=32*b+22 by omega]
  simpa using dHazard a b

theorem d0Gap (a b : Nat) : nrun 5 (d0 a (32*b+3)) = some (d0 (32*a+7) b) := by
  unfold d0
  have h := dGap a (2*b)
  rw [show 2*(32*b+3)=32*(2*b)+6 by omega]
  simpa using h

theorem d0Merge (a b : Nat) : nrun 9 (d0 a (32*b+19)) = some (d0 (2*a) (16*b+15)) := by
  unfold d0
  rw [show (9:Nat)=5+4 by decide,nrun_add,show 2*(32*b+19)=32*(2*b+1)+6 by omega]
  have h := dGap a (2*b+1)
  simp only [Nat.one_mul,Nat.add_zero] at h
  rw [h,Option.bind_some]
  have ha : pre 3 (2*(2*a))=32*a+7 := by simp [pre]; omega
  have hb : pre 4 b=16*b+15 := by simp [pre]; omega
  have g := dPump 3 (2*a) b
  rw [ha,hb] at g
  exact g

theorem d0Odd (m a b : Nat) :
    nrun (2*m+8) (d0 (pre (2*m+3) (2*a)) (2*b)) =
      some (d0 (4*a+3) (2*(4^m*(4*b+3)))) := by
  unfold d0
  rw [show 2*m+8=4+(2*m+(2+2)) by omega,
    nrun_add, show 2*m+3=(2*m+1)+2 by omega,pre_two,show 2*(2*b)=4*b by omega]
  have h := dE0_3 (pre (2*m+1) (2*a)) b
  simp only [Nat.one_mul,Nat.add_zero] at h
  rw [h,Option.bind_some, nrun_add,pre_add]
  rw [show 16*b+13=4*(4*b+3)+1 by omega,bPump,Option.bind_some,nrun_add]
  have h' := bOdd1 a (4^m*(4*b+3))
  simp only [Nat.one_mul,Nat.add_zero] at h'
  rw [show pre 1 (2*a)=4*a+1 by simp [pre]; omega,h',Option.bind_some]
  have g := bZero a (4*(4^m*(4*b+3)))
  simp only [Nat.one_mul,Nat.add_zero] at g
  rwa [show 16*(4^m*(4*b+3))=4*(4*(4^m*(4*b+3))) by omega,
    show 2*(2*(4^m*(4*b+3)))=4*(4^m*(4*b+3)) by omega]

theorem d0Even (m a b : Nat) :
    nrun (2*m+10) (d0 (pre (2*m+4) (2*a)) (2*b)) =
      some (d0 (8*a+7) (2*(4^m*(4*b+3)))) := by
  unfold d0
  rw [show 2*m+10=4+(2*(m+1)+4) by omega,nrun_add,
    show 2*m+4=2*(m+1)+2 by omega,pre_two,show 2*(2*b)=4*b by omega]
  have h := dE0_3 (pre (2*(m+1)) (2*a)) b
  simp only [Nat.one_mul,Nat.add_zero] at h
  rw [h,Option.bind_some,nrun_add,show 16*b+13=4*(4*b+3)+1 by omega,bPump,Option.bind_some]
  have g := bEven a (4^(m+1)*(4*b+3))
  simp only [Nat.one_mul,Nat.add_zero] at g
  rw [Nat.pow_succ,Nat.mul_assoc] at g
  have hc : 4^m*(4*(4*b+3))=2*(2*(4^m*(4*b+3))) := by
    rw [←Nat.mul_assoc,Nat.mul_comm (4^m) 4,Nat.mul_assoc]; omega
  rw [←hc]
  simpa only [Nat.pow_succ,Nat.mul_assoc] using g

theorem d0Back (h a b : Nat) :
    nrun (12+h) (d0 (pre 2 (2*pre h (2*a))) (2*b)) =
      some (d0 a (pre (5+h) b)) := by
  unfold d0
  rw [show 12+h=4+(4+(h+4)) by omega,nrun_add,pre_two,
    show 2*(2*b)=4*b by omega]
  simp only [pre] -- this unfolds only constant two-prefix and zero-prefix occurrences
  have f := dE0_3 (2*pre h (2*a)) b
  simp only [Nat.one_mul,Nat.add_zero] at f
  rw [f,Option.bind_some,nrun_add,show 16*b+13=4*(4*b+3)+1 by omega]
  have g := bEven (pre h (2*a)) (4*b+3)
  simp only [Nat.one_mul,Nat.add_zero] at g
  rw [g,Option.bind_some,←pre_three,
    show 4*b+3=2*pre 1 b+1 by simp [pre]; omega,
    show h+4=(h+3)+1 by omega,dPump,←pre_add]
  rw [show h+3+1+1=5+h by omega]

#print axioms d0Triple
#print axioms d0Single
#print axioms d0Hazard
#print axioms d0Gap
#print axioms d0Merge
#print axioms d0Odd
#print axioms d0Even
#print axioms d0Back
end BB6.Agent14Holdout11
