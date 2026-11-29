import BB429ResonanceError

namespace BB429.CoarseExit
set_option maxHeartbeats 10000000

/-- The sharp digit-weighted error estimate extends from exact U to an
    arbitrary initial U error, by subtracting its homogeneous solution. -/
theorem phase_error_bounds_shifted
    (P r a x y : Int) (n : Nat) (U V : Nat → Int) (e ph : Nat → Bool)
    (hU : U 0=a*P+x) (hV : V 0=r*P+y) (hs : PhaseBlocks U V e ph n) :
    ∀ i, i≤n →
      y+18*(i:Int)≤V i-r*P ∧ V i-r*P≤y+42*(i:Int) ∧
      (-2*(y+42*(i:Int))+6)*word4 e i≤U i-lead r a e i*P-(4:Int)^i*x ∧
      U i-lead r a e i*P-(4:Int)^i*x≤(-2*y+54)*word4 e i := by
  let U' : Nat → Int := fun i => U i-(4:Int)^i*x
  have hU' : U' 0=a*P := by simp [U',hU]
  have hs' : PhaseBlocks U' V e ph n := by
    intro i hi
    obtain ⟨hp,hu,hv⟩ := hs i hi
    refine ⟨hp,?_,hv⟩
    dsimp [U']
    rw [hu,Int.pow_succ]
    grind +ring
  intro i hi
  have h := phase_error_bounds P r a y n U' V e ph hU' hV hs' i hi
  dsimp [U'] at h
  omega

/-- In an arbitrary first resonant word, the post-cancellation coefficient
    has slope exactly 4d/3 in the outer low-cycle count j, with explicit
    word-independent bounds on its additive error. The rank error likewise
    has slope 72. This theorem does not assume any parity of the digits. -/
theorem first_half_affine_envelope
    (s j : Nat) (d P : Int) (U V : Nat → Int) (e ph : Nat → Bool) (q : State)
    (hres : d=18+216*word4 (fun k => !e k) (2*s))
    (hzero : lead (lowR s) (lowA s d) e (2*s+2)=0)
    (ht : e (2*s)=true) (hf : e (2*s+1)=false)
    (hU : U 0=lowA s d*P+2*d+48*(j:Int))
    (hV : V 0=lowR s*P+3*d+9+72*(j:Int))
    (hs : PhaseBlocks U V e ph (2*s+2))
    (hUq : Uc q=2*U (2*s)-V (2*s)+27)
    (hVq : Vc q=V (2*s)+33) :
    let F := (16:Int)^s
    let B := word4 e (2*s)
    let L := 12*d*F-(36*d+72+1008*(s:Int))*B-9*d+54-252*(s:Int)
    let H := 12*d*F-(36*d-216)*B-9*d+54-108*(s:Int)
    L≤3*Uc q-4*d*(j:Int) ∧ 3*Uc q-4*d*(j:Int)≤H ∧
    72*(j:Int)+3*d+42+36*(s:Int)≤Vc q-lowR s*P ∧
    Vc q-lowR s*P≤72*(j:Int)+3*d+42+84*(s:Int) := by
  let F := (16:Int)^s
  let B := word4 e (2*s)
  let x := 2*d+48*(j:Int)
  let y := 3*d+9+72*(j:Int)
  have hU' : U 0=lowA s d*P+x := by dsimp [x]; omega
  have hV' : V 0=lowR s*P+y := by dsimp [y]; omega
  have herr := phase_error_bounds_shifted P (lowR s) (lowA s d) x y (2*s+2) U V e ph hU' hV' hs (2*s) (by omega)
  have hp : (4:Int)^(2*s)=F := by dsimp [F]; rw [Int.pow_mul]; rfl
  rw [hp] at herr
  have hz : 2*lead (lowR s) (lowA s d) e (2*s)=lowR s := by
    rw [show 2*s+2=(2*s+1)+1 by omega,lead,lead,ht,hf] at hzero
    simp at hzero
    omega
  have hmul := congrArg (fun a : Int => a*P) hz
  simp only [Int.mul_assoc] at hmul
  have hc := word4_complement e (2*s)
  rw [hp] at hc
  have hslope : 3*(96*F-288*B-72)=4*d := by dsimp [B]; omega
  have hslopeJ := congrArg (fun a : Int => a*(j:Int)) hslope
  dsimp [x,y] at herr
  push_cast at herr
  dsimp only
  change 12*d*F-(36*d+72+1008*(s:Int))*B-9*d+54-252*(s:Int)≤3*Uc q-4*d*(j:Int) ∧
    3*Uc q-4*d*(j:Int)≤12*d*F-(36*d-216)*B-9*d+54-108*(s:Int) ∧ _ ∧ _
  change _ ∧ _ ∧ 72*(j:Int)+3*d+42+36*(s:Int)≤Vc q-lowR s*P ∧
    Vc q-lowR s*P≤72*(j:Int)+3*d+42+84*(s:Int)
  change _ ∧ _ ∧ (-2*(3*d+9+72*(j:Int)+42*(2*(s:Int)))+6)*B≤_ ∧ _≤(-2*(3*d+9+72*(j:Int))+54)*B at herr
  grind +ring

#print axioms phase_error_bounds_shifted
#print axioms first_half_affine_envelope
end BB429.CoarseExit
