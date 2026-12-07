import GuardEvenDouble
namespace H023.Frontier

/-- All full resets before a certified stopping level, preserving
an arbitrary suffix and its protected distance. -/
theorem safe_reset_prefix (J a s j d : Nat) (v : Stream)
    (ha : 1≤a) (hj : j+a*3^s=J+a+s)
    (hstop : j<2*(a*3^s-1)) :
    ∃ t, SafePath (D (pair true false J v) false (unary 1 (2*(a-1)+1)))
      (d+2*J) t
      (D (pair true false j v) false (unary 1 (2*(a*3^s-1)+1))) (d+2*j) := by
  induction s generalizing J a j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero] at hj hstop ⊢
    have he : J=j := by omega
    subst J
    exact ⟨0,.nil _ _⟩
  | succ s ih =>
    have hpow : a*3^(s+1)=(3*a)*3^s := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hpow] at hj hstop ⊢
    have hmul := Nat.mul_le_mul_left (3*a) (tail_pow_three_le s)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have hsl : s≤3*a*s := by
      calc
        s = 1*s := by simp
        _ ≤ 3*a*s := Nat.mul_le_mul_right s (by omega)
    have hgo : 2*(a-1)<J := by omega
    let J' := J-2*(a-1)-1
    let a' := 3*a
    have hj' : j+a'*3^s=J'+a'+s := by dsimp [a',J']; omega
    obtain ⟨t,ht⟩ := ih J' a' j (by dsimp [a']; omega) hj' hstop
    have hr := safe_tail_full_reset J' (a-1) d v
    rw [show J'+2*(a-1)+1=J by dsimp [J']; omega,
        show 3*(a-1)+2=a'-1 by dsimp [a']; omega] at hr
    exact ⟨_,SafePath.join hr ht⟩

theorem At.distinguished_reset_prefix {F t J s j : Nat}
    (h : At F t (counter J 1 5) (2*J+1))
    (he : j+3^(s+1)=J+3+s) (hl : j<2*(3^(s+1)-1)) :
    ∃ u, At F (t+u) (counter j 1 (2*(3^(s+1)-1)+1)) (2*j+1) := by
  have hp : 3*3^s=3^(s+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  obtain ⟨u,hu⟩ := safe_reset_prefix J 3 s j 1 (cons true zero) (by decide)
    (by simpa only [hp] using he) (by simpa only [hp] using hl)
  rw [hp] at hu
  have hu' : SafePath (counter J 1 5) (2*J+1) u
      (counter j 1 (2*(3^(s+1)-1)+1)) (2*j+1) := by
    simpa only [counter,alt,show 1+2*J=2*J+1 by omega,show 1+2*j=2*j+1 by omega] using hu
  exact ⟨u,SafePath.join h hu'⟩

/-- The final odd-low round stops immediately BEFORE its last
primitive move into the as-yet untouched new left cell. -/
theorem safe_pre_odd_low (p a : Nat) :
    SafePath (counter 1 p (a+3)) 3 (6*p+17)
      (⟨.C,zero,false,cons false (unary (p+2) (a+1))⟩ : Cfg) 0 := by
  have h1 := safe_triple p 3 (alt 1) (rep true a zero)
  have h2 : SafePath (D (alt 1) true (unary (p+1) (a+1))) 3 11
      (⟨.C,zero,false,cons false (unary (p+2) (a+1))⟩ : Cfg) 0 := by
    apply guardedRun_sound
    rfl
  have h1' : SafePath (counter 1 p (a+3)) 3 (6*p+6)
      (D (alt 1) true (unary (p+1) (a+1))) 3 := by
    simpa only [counter,unary,rep_succ,show a+3=a+1+1+1 by omega] using h1
  simpa only [show 6*p+6+11=6*p+17 by omega] using SafePath.join h1' h2

/-- The first D contact at the root following an odd residual is
part of the source theorem, not inferred from a root endpoint. -/
theorem At.odd_low_contact {F t p a : Nat}
    (h : At F t (counter 1 p (a+3)) 3) :
    FirstContact F (t+6*p+17) .D (unary (p+3) (a+1)) ∧
    RootAt (F+1) (t+6*p+18) (unary (p+3) (a+1)) := by
  have hp := SafePath.join h (safe_pre_odd_low p a)
  have hl : leftward (⟨.C,zero,false,cons false (unary (p+2) (a+1))⟩ : Cfg)=true := rfl
  have hs : step (⟨.C,zero,false,cons false (unary (p+2) (a+1))⟩ : Cfg)=
      some (root (unary (p+3) (a+1))) := by
    rfl
  constructor
  · exact ⟨_,by simpa only [Nat.add_assoc] using hp,hl,hs⟩
  · have hlast : SafePath (⟨.C,zero,false,cons false (unary (p+2) (a+1))⟩ : Cfg)
        1 1 (root (unary (p+3) (a+1))) 0 := by
      apply guardedRun_sound
      rfl
    have hh := SafePath.join (hp.addDepth 1) hlast
    simpa only [RootAt,Nat.zero_add,Nat.add_assoc,show 17+1=18 by decide] using hh

/-- Exact guarded odd residual drain with the newly born D record. -/
theorem At.drain_odd_level_contact {F t J s j : Nat}
    (h : At F t (counter J 1 5) (2*J+1))
    (he : j+3^(s+1)=J+3+s) (hl : j<2*(3^(s+1)-1)) (ho : j%2=1) :
    let p := 4+3*(j/2)
    let m := 2*(3^(s+1)-1)-2*(j/2)-1
    ∃ u, RootAt (F+1) (t+u+1) (unary p m) ∧
      FirstContact F (t+u) .D (unary p m) := by
  let r := 3^(s+1)-1
  let k := j/2
  obtain ⟨u,hu⟩ := h.distinguished_reset_prefix he hl
  have hj : j=1+2*k := by dsimp [k]; omega
  rw [hj] at hu
  have h1 := safe_tail_rounds 1 k 1 (2*(r-k)) 1 (cons true zero)
  have h1' : SafePath (counter (1+2*k) 1 (2*r+1)) (2*(1+2*k)+1)
      (9*k*k+15*k) (counter 1 (1+3*k) (2*(r-k)+1)) 3 := by
    simpa only [counter,alt,show 2*(r-k)+2*k+1=2*r+1 by omega,
      show 1+2*(1+2*k)=2*(1+2*k)+1 by omega] using h1
  have h2 := SafePath.join hu h1'
  let a := 2*(r-k)-2
  have ha : 2*(r-k)+1=a+3 := by dsimp [a]; omega
  rw [ha] at h2
  obtain ⟨hc,hr⟩ := At.odd_low_contact h2
  have hP : 1+3*k+3=4+3*k := by omega
  have hM : a+1=2*r-2*k-1 := by dsimp [a]; omega
  rw [hP,hM] at hc hr
  refine ⟨u+(9*k*k+15*k)+6*(1+3*k)+17,?_,?_⟩
  · simpa only [r,k,Nat.add_assoc,show 17+1=18 by decide] using hr
  · simpa only [r,k,Nat.add_assoc] using hc

/-- Exact even residual drain, with a single new left cell. -/
theorem At.drain_even_level {F t J s j : Nat}
    (h : At F t (counter J 1 5) (2*J+1))
    (he : j+3^(s+1)=J+3+s) (hl : j<2*(3^(s+1)-1)) (ho : j%2=0) :
    let p := 2+3*(j/2)
    let m := 2*(3^(s+1)-1)-2*(j/2)-1
    ∃ u, RootAt (F+1) (t+u) (cons false (cons false (unary p m))) := by
  let r := 3^(s+1)-1
  let k := j/2
  obtain ⟨u,hu⟩ := h.distinguished_reset_prefix he hl
  have hj : j=2*k := by dsimp [k]; omega
  rw [hj] at hu
  have h1 := safe_tail_rounds 0 k 1 (2*(r-k)) 2 (cons true zero)
  have h1' : SafePath (counter (2*k) 1 (2*r+1)) (2*(2*k)+2)
      (9*k*k+15*k) (counter 0 (1+3*k) (2*(r-k)+1)) 2 := by
    simpa only [counter,alt,Nat.zero_add,Nat.mul_zero,pair_zero,
      show 2*(r-k)+2*k+1=2*r+1 by omega,
      show 2+2*(2*k)=2*(2*k)+2 by omega] using h1
  let a := 2*(r-k)-2
  have ha : 2*(r-k)+1=a+3 := by dsimp [a]; omega
  have hM : a+1=2*r-2*k-1 := by dsimp [a]; omega
  have h2 := safe_triple (1+3*k) 2 (cons true zero) (rep true a zero)
  have h3 := safe_d11 zero (cons false (pair true false (1+3*k) (cons true (rep true a zero)))) true false 0
  have h3' : SafePath (D (cons true zero) true
      (pair true false (1+3*k+1) (cons true (rep true a zero)))) 2 4
      (D zero false (cons false (cons false (pair true false (1+3*k+1) (cons true (rep true a zero)))))) 0 := by
    simpa only [zero_cons,pair_succ,Bool.not_true] using h3
  have h4 := SafePath.join h2 h3'
  have h4' : SafePath (counter 0 (1+3*k) (2*(r-k)+1)) 2 (6*(1+3*k)+10)
      (root (cons false (cons false (unary (2+3*k) (2*r-2*k-1))))) 0 := by
    simpa only [counter,alt,pair_zero,unary,root,ha,←hM,rep_succ,
      show a+3=a+1+1+1 by omega,show 1+3*k+1=2+3*k by omega,
      show 6*(1+3*k)+6+4=6*(1+3*k)+10 by omega] using h4
  have h12 := SafePath.join h1' h4'
  have h12' : SafePath (counter (2*k) 1 (2*r+1)) (2*(2*k)+1+1)
      (9*k*k+15*k+(6*(1+3*k)+10))
      (root (cons false (cons false (unary (2+3*k) (2*r-2*k-1))))) 0 := by
    simpa only [show 2*(2*k)+1+1=2*(2*k)+2 by omega] using h12
  have hh := At.extend (k:=1) hu h12'
  exact ⟨u+(9*k*k+15*k+(6*(1+3*k)+10)),by simpa only [At,RootAt,Nat.add_assoc,r,k] using hh⟩

#print axioms safe_reset_prefix
#print axioms At.distinguished_reset_prefix
#print axioms safe_pre_odd_low
#print axioms At.odd_low_contact
#print axioms At.drain_odd_level_contact
#print axioms At.drain_even_level

end H023.Frontier
