import Q0FastBarrier

namespace BB429Q0Macro.RankBarrier
open BB429Q0Macro
set_option maxHeartbeats 2000000

private theorem join {w v : List Digit} {p y q z P Y : Nat}
    (h : Trace w p y q z) (h' : Trace v q z P Y) : Trace (w++v) p y P Y := by
  induction h with
  | nil => exact h'
  | cons d hd tail ih => exact .cons d hd (ih h')

private theorem singleton_trace (d : Digit) {p y P Y : Nat}
    (hp : P=p+cost d) (hy : 16*Y=num d p y) : Trace [d] p y P Y := by
  have hd : num d p y%16=0 := by rw [←hy]; simp
  have hY : nextY d p y=Y := by unfold nextY; omega
  have hP : nextP d p=P := by unfold nextP; omega
  exact .cons d hd (by rw [hP,hY]; exact .nil ..)

private theorem zeros (n p y : Nat) :
    Trace (List.replicate n .zero) p (16^n*y) (p+3*n) y := by
  induction n generalizing p with
  | zero => simpa using Trace.nil p y
  | succ n ih =>
    have he : 16^(n+1)*y=16*(16^n*y) := by rw [Nat.pow_succ]; ac_rfl
    have h := singleton_trace .zero (p:=p) (y:=16^(n+1)*y) (P:=p+3) (Y:=16^n*y) (by rfl) (by simpa [num,digit,offset] using he.symm)
    have hh := join h (ih (p+3))
    rw [show p+3+3*n=p+3*(n+1) by omega] at hh
    simpa [List.replicate_succ] using hh

private theorem fives (n p y g : Nat) (hg : p=3*y+16^n*g) :
    ∃ Y, Trace (List.replicate n .five) p y (p+6*n) Y ∧ p+6*n=3*Y+g := by
  induction n generalizing p y with
  | zero => exact ⟨y,by simpa using Trace.nil p y,by simpa using hg⟩
  | succ n ih =>
    let G := 16^n*g
    let z := y+5*G+2
    have hG : 16^(n+1)*g=16*G := by dsimp [G]; rw [Nat.pow_succ]; ac_rfl
    rw [hG] at hg
    have h1 := singleton_trace .five (p:=p) (y:=y) (P:=p+6) (Y:=z) (by rfl) (by simp [num,digit,offset,z]; omega)
    obtain ⟨Y,hY,he⟩ := ih (p+6) z (by dsimp [z,G] at *; omega)
    have hh := join h1 hY
    rw [show p+6+6*n=p+6*(n+1) by omega] at hh he
    exact ⟨Y,by simpa [List.replicate_succ] using hh,he⟩

/-- Infinite explicit family of strict two-row counterexamples.
    Every a=23 mod 64 fails at k=5a+2. -/
theorem crossing_family (j : Nat) : Cross2 (23+64*j) 0 (5*(23+64*j)+2) := by
  let a := 23+64*j
  let k := 5*a+2
  let h := k-2
  let R := 16^h
  let M := 16^k
  let p := a*M-3*k-3
  let y := 13*R
  have hk : k=h+2 := by dsimp [h,k,a]; omega
  have hk2 : 2≤k := by dsimp [k,a]; omega
  have hR : 0<R := Nat.pow_pos (by decide)
  have hM : M=256*R := by dsimp [M,R]; rw [hk,Nat.pow_add]; simp; ac_rfl
  have hpow : k+1≤R := by
    have hb : ∀ n : Nat, 1≤n → n+3≤16^n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro _
        by_cases hn : 1≤n
        · rw [Nat.pow_succ]; have := ih hn; omega
        · have hn0 : n=0 := by omega
          subst n; decide
    have hmin : 1≤h := by dsimp [h,k,a]; omega
    have := hb h hmin
    omega
  have ha : 23≤a := by dsimp [a]; omega
  have haR : 23*R≤a*R := Nat.mul_le_mul_right R ha
  have haM : 256*(23*R)≤a*M := by
    rw [hM,show a*(256*R)=256*(a*R) by ac_rfl]
    exact Nat.mul_le_mul_left 256 haR
  have hp : p+3*k+3=a*M := by dsimp [p]; omega
  have hp0 : 0<y := by dsimp [y]; omega
  have hstrict : 3*y<p := by dsimp [y]; omega
  let A := a*M
  have hzero1 := zeros h p 13
  have hz1 : p+3*h=A-9 := by dsimp [A]; omega
  have hy1 : 16^h*13=y := by dsimp [y,R]; ac_rfl
  rw [hz1,hy1] at hzero1
  have hR16 : 16^(h+1)=16*R := by dsimp [R]; rw [Nat.pow_succ]; ac_rfl
  have hA : 9≤A := by dsimp [A]; omega
  have hfive1 : Trace [.five] (A-9) 13 (A-3) (5*a*(16*R)) := by
    apply singleton_trace .five
    · simp [cost]; omega
    · simp [num,digit,offset]
      dsimp [A]
      rw [hM,show a*(256*R)=256*(a*R) by ac_rfl]
      have he : 16*(5*a*(16*R))=1280*(a*R) := by ac_rfl
      rw [he]
      omega
  have hzero2 := zeros 1 (A-3) (5*a*R)
  have hz2 : A-3+3*1=A := by omega
  have hy2 : 16^1*(5*a*R)=5*a*(16*R) := by simp; ac_rfl
  rw [hz2,hy2] at hzero2
  let w := List.replicate h Digit.zero ++ [Digit.five] ++ [Digit.zero]
  have hw : Trace w p y A (5*a*R) := join (join hzero1 hfive1) hzero2
  have hv0 := zeros h A (5*a)
  have hv0' : 16^h*(5*a)=5*a*R := by dsimp [R]; ac_rfl
  rw [hv0'] at hv0
  have hvRank : A+3*h=3*(5*a)+16^2*(a*R) := by
    have hA' : A=256*(a*R) := by dsimp [A]; rw [hM]; ac_rfl
    rw [hA']
    dsimp [h,k]
    omega
  obtain ⟨Y2,hv5,hgap2⟩ := fives 2 (A+3*h) (5*a) (a*R) hvRank
  let v := List.replicate h Digit.zero ++ List.replicate 2 Digit.five
  have hv : Trace v A (5*a*R) (A+3*h+12) Y2 := join hv0 hv5
  have hg2 : A+3*h+12=3*Y2+16^h*a := by
    have he : a*R=16^h*a := by dsimp [R]; ac_rfl
    rw [←he]; exact hgap2
  obtain ⟨Y3,hz5,hgap3⟩ := fives h (A+3*h+12) Y2 a hg2
  have hAdiv : A=256*(a*R) := by dsimp [A]; rw [hM]; ac_rfl
  have hY3 : 3*Y3=256*(a*R+4+11*j) := by
    rw [hAdiv] at hgap3
    dsimp [h,k,a] at hgap3 ⊢
    omega
  have hdiv : 16^2*(Y3/256)=Y3 := by omega
  have hz0 := zeros 2 (A+3*h+12+6*h) (Y3/256)
  rw [hdiv] at hz0
  let z := List.replicate h Digit.five ++ List.replicate 2 Digit.zero
  have hz : Trace z (A+3*h+12) Y2 (A+3*h+12+6*h+6) (Y3/256) := join hz5 hz0
  change Cross2 a 0 k
  refine ⟨w,v,z,p,y,5*a*R,A+3*h+12,Y2,A+3*h+12+6*h+6,Y3/256,?_,?_,?_,hp0,hstrict,?_,?_,hz⟩
  · simp [w]; omega
  · simp [v]; omega
  · simp [z]; omega
  · simpa [A,M] using hw
  · simpa [A,M] using hv

theorem crossing117 : Cross2 23 0 117 := by simpa using crossing_family 0

/-- The original all-scale five-coefficient barrier premise is false. -/
theorem barrierFast_23_117_false : barrierFast 23 117=false := by
  cases h : barrierFast 23 117
  · rfl
  · exact False.elim (barrierFast_sound h (by decide : 0<6) crossing117)

#print axioms crossing_family
#print axioms crossing117
#print axioms barrierFast_23_117_false
end BB429Q0Macro.RankBarrier
