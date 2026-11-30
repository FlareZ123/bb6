import PeriodicPairSeparation

namespace Agent27.G16.PeriodicPair

def weight : List Int → Int
  | [] => 0
  | u::us => u+2*weight us

def rep (w : List Int) : Nat → List Int
  | 0 => []
  | n+1 => w ++ rep w n

theorem weight_append (a b : List Int) :
    weight (a++b)=weight a+(2:Int)^a.length*weight b := by
  induction a with
  | nil => simp [weight]
  | cons u us ih =>
    simp only [List.cons_append,weight,List.length_cons,ih,Int.pow_succ]
    simp only [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem rep_length (w : List Int) (q : Nat) :
    (rep w q).length=q*w.length := by
  induction q with
  | zero => simp [rep]
  | succ q ih => simp [rep,ih,Nat.succ_mul,Nat.add_comm]

theorem weighted_period (w : List Int) (q : Nat) :
    ((2:Int)^w.length-1)*weight (rep w q) =
      ((2:Int)^(q*w.length)-1)*weight w := by
  induction q with
  | zero => simp [rep,weight]
  | succ q ih =>
    rw [rep,weight_append,Nat.succ_mul,Int.pow_add]
    let D : Int := (2:Int)^w.length
    let E : Int := (2:Int)^(q*w.length)
    let V : Int := weight w
    let U : Int := weight (rep w q)
    change (D-1)*(V+D*U)=(E*D-1)*V
    change (D-1)*U=(E-1)*V at ih
    calc
      (D-1)*(V+D*U) = (D-1)*V+D*((D-1)*U) := by
        simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      _ = (D-1)*V+D*((E-1)*V) := by rw [ih]
      _ = (E*D-1)*V := by
        simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
        omega

theorem periodic_weight_identity (u w v : List Int) (q : Nat) :
    ((2:Int)^w.length-1)*weight (u++rep w q++v) =
      ((2:Int)^w.length-1)*weight u - (2:Int)^u.length*weight w +
      (2:Int)^(u.length+q*w.length)*(weight w+((2:Int)^w.length-1)*weight v) := by
  rw [weight_append,weight_append,List.length_append,rep_length,Int.pow_add]
  let H : Int := (2:Int)^w.length-1
  let P : Int := (2:Int)^u.length
  let E : Int := (2:Int)^(q*w.length)
  let U : Int := weight u
  let W : Int := weight w
  let V : Int := weight v
  let X : Int := weight (rep w q)
  have ih := weighted_period w q
  change H*X=(E-1)*W at ih
  change H*(U+P*X+P*E*V)=H*U-P*W+P*E*(W+H*V)
  calc
    H*(U+P*X+P*E*V) = H*U+P*(H*X)+P*E*(H*V) := by
      simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    _ = H*U+P*((E-1)*W)+P*E*(H*V) := by rw [ih]
    _ = H*U-P*W+P*E*(W+H*V) := by
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      omega

/-- The explicit late exception condition; no bound on initial pair size.
    The gate premise is the exact Mersenne congruence written as an equality.
    The weighted-prefix premise is an instance of periodic_weight_identity. -/
theorem late_periodic_exception (H N p b r j : Nat)
    (F U W V X l : Int)
    (hN : 0<N) (hr : r≤N)
    (hH : (H:Int)=(2:Int)^N-1)
    (htr : ∃ t:Int, W=V+(2:Int)^r*t)
    (hj : j≤b+r)
    (hw : (H:Int)*X=(H:Int)*U-(2:Int)^p*W+
      (2:Int)^b*(W+(H:Int)*V))
    (hm : F+1-2*X-(2:Int)^(b+r)=
      (2:Int)^j+l*((2:Int)^(b+r+1)-1))
    (hgap : (H+1)*((H:Int)*(F+1-2*U+l)+(2:Int)^(p+1)*W).natAbs < 2^(b+r)) :
    ∃ z y : Int, W=(H:Int)*z ∧ z+V=(2:Int)^r*y ∧
      j=b+r ∧ F=2*U-(2:Int)^(p+1)*z+y := by
  let L : Int := (H:Int)*(F+1-2*U+l)+(2:Int)^(p+1)*W
  let A : Int := 2*(W+(H:Int)*V)+(H:Int)*(2:Int)^r+l*(H:Int)*(2:Int)^(r+1)
  have hmain : L=(H:Int)*(2:Int)^j+(2:Int)^b*A := by
    have h := congrArg (fun x:Int => (H:Int)*x) hm
    dsimp only at h
    rw [Int.pow_add,show b+r+1=b+(r+1) by omega,Int.pow_add] at h
    dsimp [L,A]
    simp only [Int.pow_succ,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h ⊢
    have hw' := congrArg (fun x:Int => 2*x) hw
    dsimp only at hw'
    simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at hw'
    omega
  obtain ⟨C,hC,hA⟩ := phase_odd_factor N r hN hr W V l htr
  have hA' : A=(2:Int)^r*C := by simpa [A, hH] using hA
  have hmain' : L=(H:Int)*(2:Int)^j+(2:Int)^(b+r)*C := by
    rw [hmain,hA',Int.pow_add,Int.mul_assoc]
  have hHodd : H%2=1 := by
    have h := pow_even N hN
    omega
  obtain ⟨hL,hj',hC'⟩ := late_resonance H j (b+r) L C hHodd hC hj hgap hmain'
  let y : Int := -l-1
  let z : Int := (2:Int)^r*y-V
  have hW : W=(H:Int)*z := by
    have h := hA'
    rw [hC'] at h
    dsimp [A] at h
    dsimp [z,y]
    simp only [Int.pow_succ,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h ⊢
    omega
  have hZ : z+V=(2:Int)^r*y := by dsimp [z]; omega
  have hn : (H:Int)≠0 := by omega
  have hLf : (H:Int)*(F+1-2*U+l+(2:Int)^(p+1)*z)=(H:Int)*0 := by
    have h := hL
    dsimp [L] at h
    rw [hW] at h
    simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.mul_zero] at h ⊢
    omega
  have hc := Int.eq_of_mul_eq_mul_left hn hLf
  refine ⟨z,y,hW,hZ,hj',?_⟩
  dsimp [y]
  omega

end Agent27.G16.PeriodicPair

#print axioms Agent27.G16.PeriodicPair.periodic_weight_identity
#print axioms Agent27.G16.PeriodicPair.late_periodic_exception
