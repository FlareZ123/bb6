import FastDrain
import GuardedHistory
import AdmissibleFrontier

namespace H023.Frontier

/-- A chronology at an interior head location, with F the certified
    leftmost depth and n the distance from the head to that frontier. -/
def At (F t : Nat) (c : Cfg) (n : Nat) : Prop :=
  SafePath S F t c n

theorem At.extend {F t n k u m : Nat} {c v : Cfg}
    (h : At F t c n) (path : SafePath c (n+k) u v m) :
    At (F+k) (t+u) v m :=
  SafePath.join (h.addDepth k) path

theorem RootAt.contact_from {F t k u : Nat} {w r : Stream} {q : Q}
    {pre : Cfg} (h : RootAt F t w)
    (path : SafePath (root w) k u pre 0)
    (hl : leftward pre=true) (hs : step pre=some ⟨q,zero,false,r⟩) :
    FirstContact (F+k) (t+u) q r :=
  ⟨pre,SafePath.join (by simpa only [Nat.zero_add] using h.addDepth k) path,hl,hs⟩

/-- Full O expansion, with exact extension by five previously blank cells. -/
theorem safe_root_expand (p : Nat) :
    SafePath (root (unary p 1)) 5 (4*p+11)
      (root (unary 1 (2*p+6))) 0 := by
  have h1 := safe_single_tail p 4 zero
  have h2 : SafePath (E zero (rep true (2*p+4) zero)) 4 4
      (root (unary 1 (2*p+6))) 0 := by
    apply guardedRun_sound
    rfl
  simpa only [root,show 4+1=5 by decide,show 4*p+7+4=4*p+11 by omega]
    using SafePath.join h1 h2

theorem RootAt.expand {F t p : Nat} (h : RootAt F t (unary p 1)) :
    RootAt (F+5) (t+(4*p+11)) (unary 1 (2*p+6)) :=
  h.extend (safe_root_expand p)

/-- Stop before the newly born E contact in an O expansion. -/
theorem safe_pre_expand_E (p : Nat) :
    SafePath (root (unary p 1)) 0 (4*p+6)
      ⟨.A,zero,true,rep true (2*p+3) zero⟩ 0 := by
  have h1 := safe_sweepRight p 0 zero (cons true zero)
  have h2 : SafePath (D (pair false true p zero) false (cons true zero)) (2*p) 2
      (D (pair false true (p+1) zero) false zero) (2*p+2) := by
    simpa only [zero_cons,pair_succ,Nat.zero_add] using
      safe_d01 (pair false true p zero) zero false (2*p)
  have h3 : SafePath (D (pair false true (p+1) zero) false zero) (2*p+2) 3
      (E (pair false true (p+1) zero) (rep true 2 zero)) (2*p+1) := by
    simpa only [zero_cons,rep_succ,rep_zero] using
      safe_d00 (pair false true (p+1) zero) zero (2*p+1)
  have h4 := safe_sweepE p 1 (pair false true 1 zero) (rep true 2 zero)
  rw [pair_append,pair_ones,rep_append] at h4
  have h4' : SafePath (E (pair false true (p+1) zero) (rep true 2 zero)) (2*p+1) (2*p)
      (E (pair false true 1 zero) (rep true (2*p+2) zero)) 1 := by
    simpa only [show 1+2*p=2*p+1 by omega] using h4
  have h5 : SafePath (E (pair false true 1 zero) (rep true (2*p+2) zero)) 1 1
      ⟨.A,zero,true,rep true (2*p+3) zero⟩ 0 := by
    apply guardedRun_sound
    rfl
  have hh := SafePath.join (by simpa only [Nat.zero_add] using h1)
    (SafePath.join h2 (SafePath.join h3 (SafePath.join h4' h5)))
  simpa only [root,unary,rep_succ,rep_zero,
    show 2*p+(2+(3+(2*p+1)))=4*p+6 by omega] using hh

theorem RootAt.expand_E {F t p : Nat} (h : RootAt F t (unary p 1)) :
    FirstContact F (t+4*p+6) .E (rep true (2*p+4) zero) := by
  simpa only [Nat.add_zero,Nat.add_assoc] using
    h.contact_from (safe_pre_expand_E p) (by rfl) (by rfl)

theorem RootAt.expand_B {F t p : Nat} (h : RootAt F t (unary p 1)) :
    FirstContact (F+2) (t+4*p+8) .B (rep true (2*p+6) zero) := by
  have h1 := safe_single_tail p 1 zero
  have h2 : SafePath (E zero (rep true (2*p+4) zero)) 1 1
      ⟨.A,zero,false,rep true (2*p+5) zero⟩ 0 := by
    apply guardedRun_sound
    rfl
  have hp : SafePath (root (unary p 1)) 2 (4*p+8)
      ⟨.A,zero,false,rep true (2*p+5) zero⟩ 0 := by
    simpa only [root,show 4*p+7+1=4*p+8 by omega] using SafePath.join h1 h2
  simpa only [Nat.add_assoc] using h.contact_from hp (by rfl) (by rfl)

theorem RootAt.expand_D {F t p : Nat} (h : RootAt F t (unary p 1)) :
    FirstContact (F+4) (t+4*p+10) .D (unary 1 (2*p+6)) := by
  have h1 := safe_single_tail p 3 zero
  have h2 : SafePath (E zero (rep true (2*p+4) zero)) 3 3
      ⟨.C,zero,false,cons false (rep true (2*p+6) zero)⟩ 0 := by
    apply guardedRun_sound
    rfl
  have hp : SafePath (root (unary p 1)) 4 (4*p+10)
      ⟨.C,zero,false,cons false (rep true (2*p+6) zero)⟩ 0 := by
    simpa only [root,show 4*p+7+3=4*p+10 by omega] using SafePath.join h1 h2
  simpa only [Nat.add_assoc] using h.contact_from hp (by rfl) (by rfl)

/-- Z expansion and its entire five-cell historical extension. -/
theorem safe_root_zero (q m : Nat) :
    SafePath (root (cons false (cons false (unary q m)))) 5 7
      (root (fourRoot 1 q m)) 0 := by
  apply guardedRun_sound
  rfl

theorem RootAt.zero_expand {F t q m : Nat}
    (h : RootAt F t (cons false (cons false (unary q m)))) :
    RootAt (F+5) (t+7) (fourRoot 1 q m) :=
  h.extend (safe_root_zero q m)

theorem RootAt.zero_E {F t q m : Nat}
    (h : RootAt F t (cons false (cons false (unary q m)))) :
    FirstContact F (t+2) .E
      (cons true (cons true (cons false (unary q m)))) := by
  have hp : SafePath (root (cons false (cons false (unary q m)))) 0 2
      ⟨.A,zero,true,cons true (cons false (unary q m))⟩ 0 := by
    apply guardedRun_sound
    rfl
  simpa only [Nat.add_zero] using h.contact_from hp (by rfl) (by rfl)

theorem RootAt.zero_D {F t q m : Nat}
    (h : RootAt F t (cons false (cons false (unary q m)))) :
    FirstContact (F+4) (t+6) .D (fourRoot 1 q m) := by
  have hp : SafePath (root (cons false (cons false (unary q m)))) 4 6
      ⟨.C,zero,false,cons false (cons true (cons true (cons true
        (cons true (cons false (unary q m))))))⟩ 0 := by
    apply guardedRun_sound
    rfl
  exact h.contact_from hp (by rfl) (by rfl)

theorem safe_four_to_two (P q m : Nat) :
    SafePath (root (fourRoot P q m)) 2 (6*P+10)
      (root (twoRoot (P+2) q m)) 0 := by
  have hp := safe_triple P 2 zero (cons true (cons false (unary q m)))
  have hh := safe_d11 zero
    (cons false (pair true false P (cons true (cons true (cons false (unary q m))))))
    false false 0
  simp only [zero_cons, Nat.zero_add] at hh
  simpa only [root,fourRoot,twoRoot,zero_cons,pair_succ,Bool.not_false,
    show 6*P+6+4=6*P+10 by omega] using SafePath.join hp hh

theorem RootAt.four_to_two {F t P q m : Nat} (h : RootAt F t (fourRoot P q m)) :
    RootAt (F+2) (t+(6*P+10)) (twoRoot (P+2) q m) :=
  h.extend (safe_four_to_two P q m)

/-- V's terminal double consumes no new depth. -/
theorem safe_double_entry (p n : Nat) :
    SafePath (root (unary (p+1) 2)) n (2*(p+1)+25)
      (counter p 1 5) (n+2*p+1) := by
  have h1 := safe_sweepRight (p+1) n zero (rep true 2 zero)
  have h2 : SafePath (D (pair false true (p+1) zero) false (rep true 2 zero))
      (n+2*(p+1)) 2 (D (pair false true (p+2) zero) true zero) (n+2*(p+1)+2) := by
    simpa only [rep_succ,rep_zero,pair_succ] using
      safe_d01 (pair false true (p+1) zero) zero true (n+2*(p+1))
  have h3a : SafePath (D (pair false true (p+2) zero) true zero)
      (n+2*(p+1)+2) 3
      (D (cons false (pair false true (p+2) zero)) true (cons true zero))
      (n+2*(p+1)+3) := by
    apply guardedRun_sound
    simp [guardedRun,step,D,left,right,nextDepth,leftward]
  have h3b := safe_d11 (cons true (pair false true (p+1) zero)) zero
    false false (n+2*(p+1)+1)
  have h3b' : SafePath (D (cons false (pair false true (p+2) zero)) true (cons true zero))
      (n+2*(p+1)+3) 4 (counter (p+1) 1 1) (n+2*(p+1)+1) := by
    simpa only [counter,alt,unary,pair_slide,pair_succ,pair_zero,rep_succ,rep_zero,
      Bool.not_false,show n+2*(p+1)+1+2=n+2*(p+1)+3 by omega] using h3b
  have h3 := SafePath.join h3a h3b'
  have h4 := safe_reset 1 (n+2*p+1) (alt p)
  have h4' : SafePath (counter (p+1) 1 1) (n+2*(p+1)+1) 16
      (counter p 1 5) (n+2*p+1) := by
    simpa only [counter,alt,pair_succ,show n+2*p+1+2=n+2*(p+1)+1 by omega] using h4
  have hh := SafePath.join h1 (SafePath.join h2 (SafePath.join h3 h4'))
  simpa only [root,unary,show 2*(p+1)+(2+(7+16))=2*(p+1)+25 by omega] using hh

theorem RootAt.double_entry {F t p : Nat} (h : RootAt F t (unary (p+1) 2)) :
    At F (t+(2*(p+1)+25)) (counter p 1 5) (2*p+1) := by
  exact SafePath.join h (by simpa only [Nat.zero_add] using safe_double_entry p 0)

theorem At.drain {F t j p r : Nat} (h : At F t (counter j p (2*r+1)) (2*j+1)) :
    RootAt (F+1) (t+(fastDrain j p r).moves) (fastDrain j p r).word := by
  have h' := h.addDepth 1
  have hp := fastDrain_safe j p r 0
  simp only [Nat.zero_add] at hp
  rw [show 2*j+1+1=2*j+2 by omega] at h'
  exact SafePath.join h' hp

#print axioms RootAt.expand_E
#print axioms RootAt.expand_B
#print axioms RootAt.expand_D
#print axioms RootAt.zero_E
#print axioms RootAt.zero_D
#print axioms RootAt.four_to_two
#print axioms RootAt.double_entry
#print axioms At.drain
end H023.Frontier
