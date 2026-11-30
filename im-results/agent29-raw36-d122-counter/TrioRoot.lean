import TrioSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace BB6.Agent29D122Trio
open Digit

def repP (P : List Bool) : Nat → Ray → Ray
  | 0,R => R
  | n+1,R => pre P (repP P n R)
theorem rep_snoc (P : List Bool) (n : Nat) (R : Ray) :
    repP P n (pre P R) = pre P (repP P n R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repP,ih]

theorem enterFrames (v : Variant) (p : Nat) (L R : Ray) :
    run v (5*p) (cutR 2 L (repP (w "100") p R)) =
      some (cutR 2 (repP (w "101") p L) R) := by
  induction p generalizing L with
  | zero => rfl
  | succ p ih =>
    have h := frameEnter v L (repP (w "100") p R)
    have H := join h (ih (pre (w "101") L))
    rw [rep_snoc] at H
    rw [show 5*(p+1)=5+5*p by omega]
    exact H

theorem exitFrames (v : Variant) (p : Nat) (L R : Ray) :
    run v (frameCost v*p) (cutL (f v) (repP (w "101") p L) (push false R)) =
      some (cutL (f v) L (repP (w "010") p (push false R))) := by
  induction p generalizing R with
  | zero => rfl
  | succ p ih =>
    have h := frameExit v (repP (w "101") p L) R
    have H := join h (ih (pre (w "100") R))
    change run v (frameCost v+frameCost v*p) _ = some (cutL (f v) L (repP (w "010") p (pre (w "010") (push false R)))) at H
    rw [rep_snoc] at H
    rw [show frameCost v*(p+1)=frameCost v+frameCost v*p by rw [Nat.mul_succ,Nat.add_comm]]
    exact H

-- Move a 1 past the repeated 010 blocks to the 100-side representation.
theorem rotateFrames (p : Nat) (R : Ray) :
    push true (repP (w "010") p (pre (w "010") R)) =
      pre (w "10") (repP (w "100") p (pre (w "10") R)) := by
  induction p generalizing R with
  | zero => rfl
  | succ p ih =>
    calc
      _ = push true (repP (w "010") p (pre (w "010") (pre (w "010") R)))  := congrArg (push true) (rep_snoc (w "010") p (pre (w "010") R)).symm
      _ = pre (w "10") (repP (w "100") p (pre (w "10") (pre (w "010") R))) := ih _
      _ = pre (w "10") (repP (w "100") p (pre (w "100") (pre (w "10") R))) := rfl
      _ = _ := congrArg (pre (w "10")) (rep_snoc (w "100") p (pre (w "10") R))

def zeros : Ray := fun _ => false
@[simp] theorem zeros_push : push false zeros = zeros := by funext n; cases n <;> rfl

def rootQ (p : Nat) (s : Ray) : Tape :=
  cutL 0 (push false zeros) (pre (w "10") (repP (w "100") p s))

theorem rootReturn {v : Variant} {s t : Ray} {n : Nat} (h : HCall v s t n) (p : Nat) :
    run v (6+(5+frameCost v)*p+n) (rootQ p s) =
      some (rootQ p (pre (w "10") t)) := by
  have h1 := rootEnter v zeros (repP (w "100") p s)
  have h2 := enterFrames v p (pre (w "101") zeros) s
  have h12 := join h1 h2
  rw [rep_snoc] at h12
  have h3 := h (pre (w "01") (repP (w "101") p zeros))
  have h123 := join h12 h3
  have h4 := frameExit0 v (repP (w "101") p zeros) t
  have h1234 := join h123 h4
  have h5 := exitFrames v p zeros (pre (w "10") t)
  have h12345 := join h1234 h5
  rw [← zeros_push] at h12345
  have h6 := rootExit v zeros (repP (w "010") p (pre (w "010") t))
  have H := join h12345 h6
  simp only [pre_cons,pre_nil,zeros_push] at H
  change run v (3+5*p+n+2+frameCost v*p+1) (rootQ p s) =
    some (cutL 0 zeros (push true (repP (w "010") p (pre (w "010") t)))) at H
  rw [rotateFrames] at H
  rw [show 3+5*p+n+2+frameCost v*p+1 = 6+(5+frameCost v)*p+n by rw [Nat.add_mul]; omega] at H
  simpa only [rootQ,zeros_push] using H

def root (p : Nat) (s : Ray) : Tape := rootQ p (pre (w "010") s)
def blank : Tape := cutL 0 zeros zeros

def seedCost (v : Variant) : Nat := if v = .iii then 12 else 10

theorem seed (v : Variant) : run v (seedCost v) blank = some (root 0 zeros) := by
  cases v <;> (simp only [seedCost,root,rootQ,repP,zeros_push]; rfl)

/-- The actual two-return operation, conditioned only on a derivation of K
on the initial raised token. All three tables have the exact same output. -/
theorem twoReturns {v : Variant} {s t : Ray} {n : Nat} (h : KCall v (push true s) t n) (p : Nat) :
    run v (18+bCost v+2*(5+frameCost v)*p+n) (root p s) =
      some (root (p+1) t) := by
  have h1 := rootReturn (h010 v s) p
  have h2 := rootReturn (h1010 h) p
  have H := join h1 h2
  rw [show 6+(5+frameCost v)*p+6+(6+(5+frameCost v)*p+(bCost v+n)) =
    18+bCost v+2*(5+frameCost v)*p+n by cases v <;> simp [bCost,frameCost] <;> omega] at H
  have e : rootQ p (pre (w "10") (pre (w "0010") t)) = root (p+1) t := by
    unfold root rootQ
    change cutL 0 (push false zeros) (pre (w "10") (repP (w "100") p (pre (w "100") (pre (w "010") t)))) = _
    rw [rep_snoc]
    rfl
  rw [e] at H
  exact H

/-- Exact source-time root map from the K derivation grammar. -/
theorem rootStep {s t : Ray} (h : K (push true s) t) (v : Variant) (p : Nat) :
    ∃ n, 0 < n ∧ run v n (root p s) = some (root (p+1) t) := by
  obtain ⟨n,hn⟩ := h.sound v
  exact ⟨_,by omega,twoReturns hn p⟩

/-- Once a closed orbit of the finite transducer is supplied, no additional
source simulation or bound is needed to establish arbitrarily long runs. -/
theorem arbitrary {rows : Nat → Ray} (h0 : rows 0 = zeros)
    (hG : ∀ p, K (push true (rows p)) (rows (p+1))) (v : Variant) (p : Nat) :
    ∃ n, p ≤ n ∧ run v n blank = some (root p (rows p)) := by
  induction p with
  | zero => exact ⟨seedCost v,by omega,h0 ▸ seed v⟩
  | succ p ih =>
    obtain ⟨n,hn,hr⟩ := ih
    obtain ⟨m,hm,hs⟩ := rootStep (hG p) v p
    exact ⟨n+m,by omega,join hr hs⟩

theorem live_every_length {rows : Nat → Ray} (h0 : rows 0 = zeros)
    (hG : ∀ p, K (push true (rows p)) (rows (p+1))) (v : Variant) (n : Nat) :
    ∃ z, run v n blank = some z := by
  obtain ⟨t,ht,h⟩ := arbitrary h0 hG v n
  rw [show t=n+(t-n) by omega,run_add] at h
  cases hn : run v n blank with
  | none => simp [hn] at h
  | some z => exact ⟨z,rfl⟩

#print axioms rootReturn
#print axioms twoReturns
#print axioms live_every_length
end BB6.Agent29D122Trio
