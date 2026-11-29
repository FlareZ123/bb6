import BB429ResonanceDefect
import BB429DoubleResonance

namespace BB429.DoubleResonance
def digits (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => f n :: digits f n

@[simp] theorem digits_length (f : Nat → Bool) (n : Nat) : (digits f n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits,ih]

/-- Reverse-list fold agrees with the time-indexed first error recurrence. -/
theorem firstFold_trace (r n : Nat) (f : Nat → Bool) (Y E : Nat → Int)
    (h : ∀ i, i<n →
      Y (i+1)=Y i+(if f i then 18 else if (r+n-1-i)%2=0 then 30 else 42) ∧
      E (i+1)=4*E i+(if f i then 6*(Y i+(if (r+n-1-i)%2=0 then 1 else -19)) else 0)) :
    firstFold r (digits f n) (Y 0) (E 0)=(Y n,E n) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have hh : ∀ i, i<n →
      Y (i+1)=Y i+(if f i then 18 else if (r+1+n-1-i)%2=0 then 30 else 42) ∧
      E (i+1)=4*E i+(if f i then 6*(Y i+(if (r+1+n-1-i)%2=0 then 1 else -19)) else 0) := by
      intro i hi
      rw [show r+1+n-1-i=r+(n+1)-1-i by omega]
      exact h i (by omega)
    have hi := h n (by omega)
    rw [show r+(n+1)-1-n=r by omega] at hi
    simp only [digits,firstFold,ih (r+1) hh,hi.1,hi.2]

/-- Reverse-list fold agrees with the time-indexed second error recurrence. -/
theorem secondFold_trace (r n : Nat) (f : Nat → Bool) (Z X : Nat → Int)
    (h : ∀ i, i<n →
      Z (i+1)=Z i+18+(if f i then 12*weight (r+n-1-i) else 0) ∧
      X (i+1)=4*X i+(if f i then -2*Z i+(if (r+n-1-i)%2=0 then 6 else 54) else 0)) :
    secondFold r (digits f n) (Z 0) (X 0)=(Z n,X n) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have hh : ∀ i, i<n →
      Z (i+1)=Z i+18+(if f i then 12*weight (r+1+n-1-i) else 0) ∧
      X (i+1)=4*X i+(if f i then -2*Z i+(if (r+1+n-1-i)%2=0 then 6 else 54) else 0) := by
      intro i hi
      rw [show r+1+n-1-i=r+(n+1)-1-i by omega]
      exact h i (by omega)
    have hi := h n (by omega)
    rw [show r+(n+1)-1-n=r by omega] at hi
    simp only [digits,secondFold,ih (r+1) hh,hi.1,hi.2]

#print axioms firstFold_trace
#print axioms secondFold_trace
end BB429.DoubleResonance

namespace BB429.CoarseExit
open BB429.DoubleResonance

/-- The canonical low-order-first list represents the exact existing word4. -/
theorem digits_word4 (e : Nat → Bool) (n : Nat) : value (digits e n)=word4 e n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits,value,word4,ih]; omega

/-- A block trace with true terminal phase has the phase determined by
    the number of remaining blocks. -/
theorem phase_from_start (U V : Nat → Int) (e ph : Nat → Bool) (n : Nat)
    (hs : PhaseBlocks U V e ph n) (hstart : ph 0=decide (n%2=0)) :
    ∀ i, i≤n → ph i=decide ((n-i)%2=0) := by
  intro i hi
  induction i with
  | zero => simpa using hstart
  | succ i ih =>
    have hstep := (hs i (by omega)).1
    rw [hstep,ih (by omega)]
    by_cases he : (n-i)%2=0
    · have hodd : (n-(i+1))%2=1 := by omega
      simp [he,hodd]
    · have heven : (n-(i+1))%2=0 := by omega
      simp [he,heven]

/-- Actual first ordinary prefix: exact lower-order midpoint, not just an envelope. -/
theorem first_half_exact_midpoint (s j : Nat) (d P : Int)
    (U V : Nat → Int) (e ph : Nat → Bool) (q : State)
    (hres : d=18+216*word4 (fun k=> !e k) (2*s))
    (hz : lead (lowR s) (lowA s d) e (2*s+2)=0)
    (ht : e (2*s)=true) (hf : e (2*s+1)=false)
    (hU : U 0=lowA s d*P+2*d+48*(j:Int))
    (hV : V 0=lowR s*P+3*d+9+72*(j:Int))
    (hs : PhaseBlocks U V e ph (2*s+2)) (hstart : ph 0=true)
    (hUq : Uc q=2*U (2*s)-V (2*s)+27)
    (hVq : Vc q=V (2*s)+33) :
    let C := digits (fun k=> !e k) (2*s)
    let c := 1+12*value C
    let m := (j:Int)+(s:Int)
    3*Uc q=72*c*m+54*c*c+54-12*(count 0 C+firstSum 0 C) ∧
    Vc q-lowR s*P=72*m+54*c+42-12*count 0 C := by
  let C := digits (fun k=> !e k) (2*s)
  let c := 1+12*value C
  let m := (j:Int)+(s:Int)
  let Y := fun i => V i-lowR s*P
  let E := errorExcess P (lowR s) (lowA s d) U V e ph
  have hd : d=18*c := by dsimp [c,C]; rw [digits_word4]; omega
  have hp : ∀ i, i≤2*s → ph i=decide ((2*s-i)%2=0) :=
    phase_from_start U V e ph (2*s) (fun i hi => hs i (by omega)) (by simpa using hstart)
  have hftrace := firstFold_trace 0 (2*s) (fun k=> !e k) Y E (by
    intro i hi
    have hphase := hp i (by omega)
    have hy := (hs i (by omega)).2.2
    have he := errorExcess_step P (lowR s) (lowA s d) U V e ph (2*s+2) i hs (by omega)
    have hpar : ((2*s-i)%2=0) ↔ ¬ ((0+2*s-1-i)%2=0) := by omega
    dsimp [Y,E]
    rw [hphase] at hy he
    by_cases hh : (2*s-i)%2=0 <;> cases hb : e i <;> simp_all <;> omega)
  have hbase : base C.length=72*(s:Int) := by dsimp [C]; rw [digits_length]; simp [base]; push_cast; omega
  have hY0 : Y 0=72*m+54*c+9-base C.length := by dsimp [Y,m]; rw [hV,hbase]; omega
  have hE0 : E 0=0 := by simp [E,errorExcess,lead,hU,hV,hstart,defect,phaseDefect]; omega
  change firstFold 0 C (Y 0) (E 0)=(Y (2*s),E (2*s)) at hftrace
  rw [hY0,hE0] at hftrace
  have hzmid : 2*lead (lowR s) (lowA s d) e (2*s)=lowR s := by
    rw [show 2*s+2=(2*s+1)+1 by omega,lead,lead,ht,hf] at hz
    simp at hz
    omega
  have hmul := congrArg (fun a : Int => a*P) hzmid
  simp only [Int.mul_assoc] at hmul
  have hphase : ph (2*s)=true := by simpa using hp (2*s) (by omega)
  have hEq : 3*Uc q=Y (2*s)+45+2*E (2*s) := by
    dsimp [Y,E,errorExcess,defect]
    rw [hphase]
    simp [phaseDefect]
    omega
  have hYq : Vc q-lowR s*P=Y (2*s)+33 := by dsimp [Y]; omega
  apply first_midpoint C m c (Uc q) (Vc q-lowR s*P) rfl
  · rw [hftrace]; exact hEq
  · rw [hftrace]; exact hYq

/-- Actual second ordinary prefix: exact endpoint error formula for the full
    padded word, including all leading zero blocks. -/
theorem second_half_exact_errors (I : Nat) (P r a y : Int)
    (U V : Nat → Int) (e ph : Nat → Bool)
    (hs : PhaseBlocks U V e ph I) (hstart : ph 0=decide (I%2=0))
    (hU : U 0=a*P) (hV : V 0=r*P+y) :
    let B := digits e I
    let G := y+18*(I:Int)
    V I-r*P=G+12*count 0 B ∧
    U I-lead r a e I*P=-2*G*value B+2*secondSum 0 B := by
  let B := digits e I
  let G := y+18*(I:Int)
  let Z := fun i => V i-r*P
  let X := fun i => U i-lead r a e i*P
  have hp := phase_from_start U V e ph I hs hstart
  have htrace := secondFold_trace 0 I e Z X (by
    intro i hi
    have hphase := hp i (by omega)
    have hpar : ((I-i)%2=0) ↔ ¬ ((0+I-1-i)%2=0) := by omega
    obtain ⟨_,hu,hv⟩ := hs i hi
    dsimp [Z,X]
    rw [lead,hu,hv,hphase]
    by_cases hh : (I-i)%2=0 <;> cases he : e i <;> simp_all [weight] <;> grind +ring)
  have hZ : Z 0=G-18*((0+B.length:Nat):Int) := by dsimp [Z,G,B]; rw [digits_length,hV]; simp; omega
  have hX : X 0=0 := by simp [X,lead,hU]
  change secondFold 0 B (Z 0) (X 0)=(Z I,X I) at htrace
  rw [hZ,hX,secondFold_exact] at htrace
  change Z I=G+12*count 0 B ∧ X I=-2*G*value B+2*secondSum 0 B
  simpa using htrace.symm

/-- At the next low-side separated burst, a leading zero forces the two
    final ordinary digits to be zero and the new 72+216C resonance. -/
theorem lead_zero_mod_eight (s : Nat) (d : Int) (e : Nat → Bool) (hd : d%8=0)
    (hz : lead (lowR s) (lowA s d) e (2*s+2)=0) :
    e (2*s)=false ∧ e (2*s+1)=false ∧ d=72+216*word4 (fun k=> !e k) (2*s) := by
  have hpow : (4:Int)^(2*s+2)=16*(16:Int)^s := by
    rw [Int.pow_add,Int.pow_mul]
    change (16:Int)^s*16=16*(16:Int)^s
    exact Int.mul_comm _ _
  have h := lead_word4 (lowR s) (lowA s d) e (2*s+2)
  rw [hz,hpow] at h
  have hfact : 0=(16:Int)^s*(16*lowA s d-432*word4 e (2*s+2)) := by
    unfold lowR at h
    grind +ring
  have hpos : 0<(16:Int)^s := Int.pow_pos (by decide)
  have h0 : lowA s d=27*word4 e (2*s+2) := by
    have hh : 16*lowA s d-432*word4 e (2*s+2)=0 := (Int.mul_eq_zero.mp hfact.symm).resolve_left (by omega)
    omega
  have hA : lowA s d%8=0 := by unfold lowA; omega
  have hw : word4 e (2*s+2)=16*word4 e (2*s)+4*(if e (2*s) then 1 else 0)+(if e (2*s+1) then 1 else 0) := by
    rw [show 2*s+2=(2*s+1)+1 by omega,word4,word4]
    omega
  have hbits : e (2*s)=false ∧ e (2*s+1)=false := by
    cases ha : e (2*s) <;> cases hb : e (2*s+1) <;> simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true] at hw <;> first | exact ⟨rfl,rfl⟩ | omega
  have hc := word4_complement e (2*s)
  rw [Int.pow_mul] at hc
  change 3*(word4 e (2*s)+word4 (fun k=> !e k) (2*s))+1=(16:Int)^s at hc
  refine ⟨hbits.1,hbits.2,?_⟩
  simp [hbits.1,hbits.2] at hw
  unfold lowA at h0
  omega

/-- Exact arithmetic of a source ordinary double resonance, using the
    genuine phase-block traces and the intermediate half-step coordinates.
    No word-length or separation approximation enters the conclusion. -/
theorem actual_double_resonance_full (s j I K : Nat) (d P P2 : Int)
    (U V U2 V2 : Nat → Int) (e ph e2 ph2 : Nat → Bool) (q p : State)
    (hres : d=18+216*word4 (fun k=> !e k) (2*s))
    (hz : lead (lowR s) (lowA s d) e (2*s+2)=0)
    (ht : e (2*s)=true) (hf : e (2*s+1)=false)
    (hU : U 0=lowA s d*P+2*d+48*(j:Int))
    (hV : V 0=lowR s*P+3*d+9+72*(j:Int))
    (hs : PhaseBlocks U V e ph (2*s+2)) (hstart : ph 0=true)
    (hUq : Uc q=2*U (2*s)-V (2*s)+27)
    (hVq : Vc q=V (2*s)+33)
    (hres2 : Uc q=18+54*word4 e2 I) (ha : Uc q%24=0)
    (hK : K+2*I=4*(j+s)+3)
    (hU2 : U2 0=Uc q*P2)
    (hV2 : V2 0=(27*(4:Int)^I)*P2+(Vc q-lowR s*P)+9*(K:Int))
    (hs2 : PhaseBlocks U2 V2 e2 ph2 I) (hstart2 : ph2 0=decide (I%2=0))
    (hpU : Uc p=U2 I) (hpV : Vc p=V2 I) :
    let C := digits (fun k=> !e k) (2*s)
    let B := digits e2 I
    let c := 1+12*value C
    let N := count 0 C
    let Q := N+firstSum 0 C
    let M := count 0 B
    let delta := (p.2:Int)-(p.1:Int)-12
    27*value B=12*c*((j:Int)+(s:Int))+9*c*c-2*Q ∧
    c*(delta-72)=(3*value B+1)*(81*value B-9*c*c+6*Q+c*(23-4*N+4*M))-75*c-c*(secondSum 0 B+12*M*value B) ∧
    delta%8=0 ∧
    Vc p-(27*(4:Int)^I)*P2=3*(36*((j:Int)+(s:Int))+18*c+23-4*N)+12*M ∧
    delta=(3*value B+1)*(36*((j:Int)+(s:Int))+18*c+23-4*N)+4*M-3-secondSum 0 B := by
  let C := digits (fun k=> !e k) (2*s)
  let B := digits e2 I
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  let M := count 0 B
  let m := (j:Int)+(s:Int)
  let delta := (p.2:Int)-(p.1:Int)-12
  obtain ⟨hmid,hY⟩ := first_half_exact_midpoint s j d P U V e ph q hres hz ht hf hU hV hs hstart hUq hVq
  change 3*Uc q=72*c*m+54*c*c+54-12*Q at hmid
  change Vc q-lowR s*P=72*m+54*c+42-12*N at hY
  have hB : Uc q=18+54*value B := by dsimp [B]; rw [digits_word4]; exact hres2
  let r := 27*(4:Int)^I
  let y := Vc q-lowR s*P+9*(K:Int)
  let G := y+18*(I:Int)
  have hG : G=3*(36*m+18*c+23-4*N) := by dsimp [G,y,m]; push_cast at hK; omega
  obtain ⟨hz2,hx2⟩ := second_half_exact_errors I P2 r (Uc q) y U2 V2 e2 ph2 hs2 hstart2 hU2 (by dsimp [r,y]; omega)
  change V2 I-r*P2=G+12*M at hz2
  change U2 I-lead r (Uc q) e2 I*P2=-2*G*value B+2*secondSum 0 B at hx2
  have hlead : 3*lead r (Uc q) e2 I=2*r := by
    rw [lead_word4,hres2]; dsimp [r]; grind +ring
  have hl := congrArg (fun a : Int => a*P2) hlead
  simp only [Int.mul_assoc] at hl
  have hd : 6*delta=2*Vc p-3*Uc p-18 := by dsimp [delta,Vc,Uc]; omega
  have hdelta : delta=(3*value B+1)*(36*m+18*c+23-4*N)+4*M-3-secondSum 0 B := by
    rw [hpU,hpV] at hd
    grind +ring
  have hscale : 27*value B=12*c*m+9*c*c-2*Q := by grind +ring
  have hc : c%2=1 := by dsimp [c]; omega
  have hlast : ∃ bs, B=true::bs := by
    cases I with
    | zero => simp [B,digits,value] at hB; omega
    | succ i =>
      refine ⟨digits e2 i,?_⟩
      have hh : e2 i=true := by
        simp [B,digits,value] at hB
        cases h : e2 i <;> simp [h] at hB ⊢ <;> omega
      simp [B,digits,hh]
  obtain ⟨bs,hbs⟩ := hlast
  have hd8 : delta%8=0 := by
    have hh := hdelta
    dsimp [M] at hh
    rw [hbs] at hh
    exact second_deviation_mod_eight bs m c N delta hc hh
  refine ⟨hscale,eliminate_scale c m N Q (value B) M (secondSum 0 B) delta hscale hdelta,hd8,?_,hdelta⟩
  rw [hpV]
  change V2 I-r*P2=3*(36*m+18*c+23-4*N)+12*M
  omega

/-- Preserve the original scale-free interface. -/
theorem actual_double_resonance (s j I K : Nat) (d P P2 : Int)
    (U V U2 V2 : Nat → Int) (e ph e2 ph2 : Nat → Bool) (q p : State)
    (hres : d=18+216*word4 (fun k=> !e k) (2*s))
    (hz : lead (lowR s) (lowA s d) e (2*s+2)=0)
    (ht : e (2*s)=true) (hf : e (2*s+1)=false)
    (hU : U 0=lowA s d*P+2*d+48*(j:Int))
    (hV : V 0=lowR s*P+3*d+9+72*(j:Int))
    (hs : PhaseBlocks U V e ph (2*s+2)) (hstart : ph 0=true)
    (hUq : Uc q=2*U (2*s)-V (2*s)+27)
    (hVq : Vc q=V (2*s)+33)
    (hres2 : Uc q=18+54*word4 e2 I) (ha : Uc q%24=0)
    (hK : K+2*I=4*(j+s)+3)
    (hU2 : U2 0=Uc q*P2)
    (hV2 : V2 0=(27*(4:Int)^I)*P2+(Vc q-lowR s*P)+9*(K:Int))
    (hs2 : PhaseBlocks U2 V2 e2 ph2 I) (hstart2 : ph2 0=decide (I%2=0))
    (hpU : Uc p=U2 I) (hpV : Vc p=V2 I) :
    let C := digits (fun k=> !e k) (2*s)
    let B := digits e2 I
    let c := 1+12*value C
    let N := count 0 C
    let Q := N+firstSum 0 C
    let M := count 0 B
    let delta := (p.2:Int)-(p.1:Int)-12
    27*value B=12*c*((j:Int)+(s:Int))+9*c*c-2*Q ∧
    c*(delta-72)=(3*value B+1)*(81*value B-9*c*c+6*Q+c*(23-4*N+4*M))-75*c-c*(secondSum 0 B+12*M*value B) ∧
    delta%8=0 := by
  obtain ⟨h1,h2,h3,_,_⟩ := actual_double_resonance_full s j I K d P P2 U V U2 V2 e ph e2 ph2 q p
    hres hz ht hf hU hV hs hstart hUq hVq hres2 ha hK hU2 hV2 hs2 hstart2 hpU hpV
  exact ⟨h1,h2,h3⟩

#print axioms actual_double_resonance_full
#print axioms actual_double_resonance
#print axioms digits_word4
#print axioms first_half_exact_midpoint
#print axioms second_half_exact_errors
#print axioms lead_zero_mod_eight
end BB429.CoarseExit
