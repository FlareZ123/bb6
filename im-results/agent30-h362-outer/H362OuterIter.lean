import H362Outer
set_option maxHeartbeats 0
namespace BB6.Agent30H362
open BB6Coverage Agent31Pump

/-- Counted acceleration through an arbitrary even unary run, preserving the tail. -/
theorem ordinaryMany (k a : Nat) (T : Bits) :
    run0 table (4*a*k+4*k*k+2*k) (D0 (p a ++ o k ++ T) []) =
      some (D0 (p (a+2*k) ++ T) []) := by
  induction k generalizing a with
  | zero => simp [o,rep,run0]
  | succ k ih =>
    have h := ih (a+2)
    rw [List.append_assoc] at h
    have H := join0 (ordinary a (o k ++ T)) h
    have hc : 4*a+6+(4*(a+2)*k+4*k*k+2*k) =
        4*a*(k+1)+4*(k+1)*(k+1)+2*(k+1) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    rw [hc,show a+2+2*k=a+2*(k+1) by omega] at H
    simpa only [oSucc,List.append_assoc,List.cons_append,List.nil_append] using H

def four (n : Nat) : Bits := rep [true,true,true,true] n

/-- Accelerate a chain of double-singleton carries with quadratic exact cost. -/
theorem doubleSingletonMany (k a c : Nat) (T : Bits) :
    run0 table (4*a*k+8*c*k+10*k*k+16*k)
      (D0 (p a ++ true::false::false::true::false::false::(p c ++ four k ++ T)) []) =
      some (D0 (p (a+k) ++ true::false::false::true::false::false::(p (c+2*k) ++ T)) []) := by
  induction k generalizing a c with
  | zero => simp [four,rep,run0]
  | succ k ih =>
    have h := ih (a+1) (c+2)
    rw [List.append_assoc] at h
    have H := join0 (doubleSingleton a c (four k ++ T)) h
    have hc : 4*a+8*c+26+(4*(a+1)*k+8*(c+2)*k+10*k*k+16*k) =
        4*a*(k+1)+8*c*(k+1)+10*(k+1)*(k+1)+16*(k+1) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    rw [hc,show a+1+k=a+(k+1) by omega,show c+2+2*k=c+2*(k+1) by omega] at H
    change run0 table _ (D0 (p a ++ true::false::false::true::false::false::(p c ++ (true::true::true::true::four k) ++ T)) []) = _
    simpa only [List.append_assoc,List.cons_append] using H
#print axioms ordinaryMany
#print axioms doubleSingletonMany
end BB6.Agent30H362
