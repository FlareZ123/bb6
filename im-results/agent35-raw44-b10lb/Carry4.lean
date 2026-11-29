import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent35.Raw44B10LB.Carry4
open BB6Coverage BB6Coverage.Agent31Pump
abbrev Bits := List Bool
abbrev z : Bool := false
abbrev o : Bool := true
inductive V where | a | b | c | d

def p : V → PartialMachine
 | .a => FAR.fromCodes [7,20,11,4,13,17,14,6,6,23,24,3]
 | .b => FAR.fromCodes [7,20,11,4,13,17,14,6,10,23,24,3]
 | .c => FAR.fromCodes [7,7,11,4,13,17,14,6,6,23,24,3]
 | .d => FAR.fromCodes [7,7,11,4,13,17,14,6,10,23,24,3]
def A : Bits := [o,o,o,z,z,z,o,o,o]
def B : Bits := [o,o,o,z,o,o,o,o,o,o]
def C : Bits := [o,o,o,z,z,o,o,o,z,z,o]
def blk : Bits := [o,o,o,z,o]
def out : Bits := [z,o,o,o,z]
def zs (n : Nat) := rep [z] n
def os (n : Nat) := rep [o] n
inductive W where
 | t0 | t1 | t2 | t3
 | a (g : Nat) (w : W) | b (g : Nat) (w : W) | c (g : Nat) (w : W)
def enc : W → Bits
 | .t0 => [o,o]
 | .t1 => [o,o,o]
 | .t2 => [o,o,o,z,o,o,o]
 | .t3 => [o,o,o,z,z,o,o,o,z,o,o,o]
 | .a g w => A ++ zs g ++ enc w
 | .b g w => B ++ zs g ++ enc w
 | .c g w => C ++ zs g ++ enc w
def inc : W → W
 | .t0 => .t2 | .t1 => .t2 | .t2 => .t3 | .t3 => .a 2 .t0
 | .a g w => .b g w | .b g w => .c g w | .c g w => .a (g+2) (inc w)
def atB (L R : Bits) : Z0 := ⟨1,L,R⟩
def scan (L R : Bits) : Z0 := atB (z::L) (o::R)
def stage (n : Nat) (w : W) : Z0 := ⟨2,[z,o],[z,o,o,o] ++ zs (n+1) ++ enc w⟩
def Reach (v : V) (a b : Z0) : Prop := ∃ n, run0 (p v) n a = some b
theorem trans {v a b c} (h : Reach v a b) (g : Reach v b c) : Reach v a c := by
 obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g; exact ⟨n+k,join0 hn hk⟩
theorem bit (v : V) (L R : Bits) : run0 (p v) 1 (atB (o::L) R) = some (atB L (z::R)) := by cases v <;> rfl
theorem block (v : V) (L R : Bits) : run0 (p v) 9 (atB (blk++L) R) = some (atB L (out++R)) := by cases v <;> rfl
theorem unzero (v : V) (n : Nat) (L R : Bits) : Reach v (atB (os n++L) R) (atB L (zs n++R)) := by
 refine ⟨1*n,?_⟩
 exact sweepL (p v) 1 [] [] [o] [z] 1 (bit v) n L R

def kzero : V → Nat | .a | .c => 3 | .b | .d => 5
theorem scanZero (v : V) (L R : Bits) : run0 (p v) (kzero v) (scan L (z::R)) = some (scan (o::L) R) := by cases v <;> rfl
theorem zeros (v : V) (n : Nat) (L R : Bits) : Reach v (scan L (zs n++R)) (scan (os n++L) R) := by
 refine ⟨kzero v*n,?_⟩
 exact sweepR (p v) 1 [z] [o] [z] [o] (kzero v) (scanZero v) n L R

def ka : V → Nat | .a | .b => 21 | .c | .d => 19
def kb : V → Nat | .a | .b => 33 | .c | .d => 29
def kc : V → Nat | .a | .b => 15 | .c | .d => 13
theorem aa (v : V) (L R : Bits) : Reach v (scan L (A++R)) (atB L (z::(B++R))) := by refine ⟨ka v,?_⟩; cases v <;> rfl
theorem bb (v : V) (L R : Bits) : Reach v (scan L (B++R)) (atB L (z::(C++R))) := by refine ⟨kb v,?_⟩; cases v <;> rfl
theorem cc (v : V) (L R : Bits) : Reach v (scan L (C++R)) (scan (blk++[o]++blk++L) R) := by refine ⟨kc v,?_⟩; cases v <;> rfl

def kt1 : V → Nat | .a | .b => 21 | .c | .d => 19
def kt2 : V → Nat | .a | .b => 35 | .c | .d => 33
theorem terminal0 (v : V) (L : Bits) : Reach v (scan L (enc .t0)) (atB L (z::enc (.t2))) := by refine ⟨19,?_⟩; cases v <;> rfl
theorem terminal1 (v : V) (L : Bits) : Reach v (scan L (enc .t1)) (atB L (z::enc (.t2))) := by refine ⟨kt1 v,?_⟩; cases v <;> rfl
theorem terminal2 (v : V) (L : Bits) : Reach v (scan L (enc .t2)) (atB L (z::enc (.t3))) := by refine ⟨kt2 v,?_⟩; cases v <;> rfl
theorem terminal3 (v : V) (L : Bits) : Reach v (scan L (enc .t3)) (atB L (z::enc (.a 2 .t0))) := by refine ⟨kt2 v,?_⟩; cases v <;> rfl

theorem zs_add (n k : Nat) : zs (n+k) = zs n ++ zs k := by
 induction n with
 | zero => simp [zs,rep]
 | succ n ih => rw [Nat.succ_add]; change z :: zs (n+k) = z :: (zs n ++ zs k); rw [ih]

theorem zs_sandwich (n : Nat) : zs (n+2) = z :: (zs n ++ [z]) := by
 rw [show n+2=1+(n+1) by omega,zs_add,zs_add n 1]; rfl

theorem scan_all (v : V) (w : W) (L : Bits) : Reach v (scan L (enc w)) (atB L (z::enc (inc w))) := by
 induction w generalizing L with
 | t0 => exact terminal0 v L
 | t1 => exact terminal1 v L
 | t2 => exact terminal2 v L
 | t3 => exact terminal3 v L
 | a g w _ => exact aa v L (zs g++enc w)
 | b g w _ => exact bb v L (zs g++enc w)
 | c g w ih =>
   have h1 := cc v L (zs g++enc w)
   have h2 := zeros v g (blk++[o]++blk++L) (enc w)
   have h3 := ih (os g++(blk++[o]++blk++L))
   have h4 := unzero v g (blk++[o]++blk++L) (z::enc (inc w))
   have h5 : Reach v (atB (blk++([o]++blk++L)) (zs g++(z::enc (inc w)))) (atB ([o]++blk++L) (out++(zs g++(z::enc (inc w))))) := ⟨9,block v _ _⟩
   have h6 : Reach v (atB ([o]++blk++L) (out++(zs g++(z::enc (inc w))))) (atB (blk++L) (z::(out++(zs g++(z::enc (inc w)))))) := ⟨1,bit v _ _⟩
   have h7 : Reach v (atB (blk++L) (z::(out++(zs g++(z::enc (inc w)))))) (atB L (out++(z::(out++(zs g++(z::enc (inc w))))))) := ⟨9,block v _ _⟩
   have H := trans h1 (trans h2 (trans h3 (trans h4 (trans h5 (trans h6 h7)))))
   simpa [enc,inc,List.append_assoc,zs_sandwich,out,A] using H

def baseL : Bits := [o,o,o,z,o,o]
def kp : V → Nat | .a | .b => 29 | .c | .d => 27
theorem prep (v : V) (R : Bits) : run0 (p v) (kp v) ⟨2,[z,o],[z,o,o,o,z]++R⟩ = some (scan baseL (z::R)) := by cases v <;> rfl
theorem finish (v : V) (R : Bits) : run0 (p v) 11 (atB baseL R) = some ⟨2,[z,o],out++R⟩ := by cases v <;> rfl
theorem stage_step (v : V) (n : Nat) (w : W) : ∃ k, 0 < k ∧ run0 (p v) k (stage n w) = some (stage (n+2) (inc w)) := by
 have h0 : run0 (p v) (kp v) (stage n w) = some (scan baseL (zs (n+1)++enc w)) := prep v (zs n++enc w)
 have h1 := zeros v (n+1) baseL (enc w)
 have h2 := scan_all v w (os (n+1)++baseL)
 have h3 := unzero v (n+1) baseL (z::enc (inc w))
 have h4 : Reach v (atB baseL (zs (n+1)++(z::enc (inc w)))) (stage (n+2) (inc w)) := by
   refine ⟨11,?_⟩
   have H := finish v (zs (n+1)++(z::enc (inc w)))
   have eq : zs (n+2+1) = z :: (zs (n+1) ++ [z]) := by simpa only [show n+2+1=n+1+2 by omega] using zs_sandwich (n+1)
   simpa [stage,eq,out,List.append_assoc] using H
 obtain ⟨j,hj⟩ := trans h1 (trans h2 (trans h3 h4))
 refine ⟨kp v+j,?_,join0 h0 hj⟩
 cases v <;> simp [kp] <;> omega

def fam (n : Nat) := stage (2*n) (Nat.rec W.t1 (fun _ w => inc w) n)
theorem first (v : V) : run0 (p v) 31 ⟨0,[],[]⟩ = some (fam 0) := by cases v <;> decide +kernel
theorem grow (v : V) (n : Nat) : ∃ k, 0 < k ∧ run0 (p v) k (fam n) = some (fam (n+1)) := by
  simpa [fam,Nat.mul_succ] using stage_step v (2*n) (Nat.rec W.t1 (fun _ w => inc w) n)
noncomputable def cost (v : V) (n : Nat) := Classical.choose (grow v n)
theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  exact never_of_growth (p v) fam 31 (cost v) (first v) (fun n => (Classical.choose_spec (grow v n)).1) (fun n => (Classical.choose_spec (grow v n)).2) m hm
#print axioms never
end BB6.Agent35.Raw44B10LB.Carry4
