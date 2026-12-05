import PairedGapAlgebra
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def phases : List Phase := [.a,.b,.c]
def continuations : List (List Bool) :=
  [[],[false],[true],[false,false],[false,true],[true,false],
   [false,true,false],[true,true,false],[false,true,true,false],
   [false,false,true,true,false]]

structure BoolContract (α : Type) where
  good : Bool
  post : Phase → α → Bool

def BoolContract.prop {α : Type} (c : BoolContract α) : Contract α :=
  ⟨c.good = true, fun p a => c.post p a = true⟩

def dead {α : Type} : BoolContract α := ⟨false,fun _ _ => false⟩

def allClass {n : Nat} (f : Fin n → Bool) : Bool := (List.finRange n).all f
def allPhase (f : Phase → Bool) : Bool := phases.all f
def allOutput {n : Nat} (f : Phase → Fin n → Bool) : Bool := allPhase (fun p => allClass (f p))

theorem allClass_sound {n : Nat} {f : Fin n → Bool} (h : allClass f = true)
    (a : Fin n) : f a = true := by
  exact List.all_eq_true.mp h a (List.mem_finRange a)

theorem allPhase_sound {f : Phase → Bool} (h : allPhase f = true) (p : Phase) :
    f p = true := by
  apply List.all_eq_true.mp h p
  cases p <;> decide

theorem allOutput_sound {n : Nat} {f : Phase → Fin n → Bool} (h : allOutput f = true)
    (p : Phase) (a : Fin n) : f p a = true :=
  allClass_sound (allPhase_sound h p) a

def checkRef {n : Nat} (c d : BoolContract (Fin n)) : Bool :=
  !c.good || (d.good && allOutput (fun p a => !d.post p a || c.post p a))

def checkThen {n : Nat} (c d : BoolContract (Fin n))
    (k : Phase → Fin n → BoolContract (Fin n)) : Bool :=
  !c.good || (d.good && allOutput (fun p a => !d.post p a ||
    ((k p a).good && allOutput (fun q z => !(k p a).post q z || c.post q z))))

theorem checkRef_sound {n : Nat} {c d : BoolContract (Fin n)}
    (h : checkRef c d = true) : Contract.Refines c.prop d.prop := by
  intro hc
  simp only [BoolContract.prop] at hc ⊢
  simp [checkRef,hc] at h
  refine ⟨h.1,?_⟩
  intro p a hp
  have hh := allOutput_sound h.2 p a
  simpa [hp] using hh

theorem checkThen_sound {n : Nat} {c d : BoolContract (Fin n)}
    {k : Phase → Fin n → BoolContract (Fin n)} (h : checkThen c d k = true) :
    Contract.Then c.prop d.prop (fun p a => (k p a).prop) := by
  intro hc
  simp only [BoolContract.prop] at hc ⊢
  simp [checkThen,hc] at h
  refine ⟨h.1,?_⟩
  intro p a hp
  have hh := allOutput_sound h.2 p a
  simp [hp] at hh
  refine ⟨hh.1,?_⟩
  intro q z hq
  have hhh := allOutput_sound hh.2 q z
  simpa [hq] using hhh

structure FiniteExitData (n : Nat) where
  empty : Fin n
  pre : Bool → Fin n → Fin n
  e : Fin n → BoolContract (Fin n)
  s : Phase → Fin n → List Bool → BoolContract (Fin n)
  sec : Fin n → Bool

def FiniteExitData.scan {n : Nat} (D : FiniteExitData n)
    (p : Phase) (a : Fin n) (P : List Bool) : BoolContract (Fin n) :=
  if P ∈ continuations then D.s p a P else dead

theorem scan_good_mem {n : Nat} (D : FiniteExitData n) (p : Phase) (a : Fin n)
    (P : List Bool) (h : (D.scan p a P).good = true) : P ∈ continuations := by
  by_cases hm : P ∈ continuations
  · exact hm
  · simp [FiniteExitData.scan,hm,dead] at h

def checkScan {n : Nat} (D : FiniteExitData n) (p : Phase) (a : Fin n)
    (P : List Bool) : Bool :=
  match p,P with
  | p,[] => !(D.scan p a []).good || (D.scan p a []).post p a
  | .a,false::P => checkRef (D.scan .a a (false::P)) (D.scan .b (D.pre true a) P)
  | .a,true::P => checkRef (D.scan .a a (true::P)) (D.scan .c (D.pre false a) P)
  | .c,false::P => checkRef (D.scan .c a (false::P)) (D.scan .a (D.pre true a) P)
  | .b,b::P => checkThen (D.scan .b a (b::P)) (D.e (D.pre b a))
      (fun p u => D.scan p u P)
  | .c,true::P => checkThen (D.scan .c a (true::P)) (D.e a)
      (fun p u => D.scan p u (false::P))

def checkDirect {n : Nat} (D : FiniteExitData n) (a : Fin n)
    (W : List Bool) (p : Phase) (U : List Bool) : Bool :=
  let c := D.e (foldWord D.pre W a)
  !c.good || c.post p (foldWord D.pre U a)

def checkExit {n : Nat} (v : Variant) (D : FiniteExitData n) (a : Fin n) : Bool :=
  checkDirect D a [false,false] .c [false,true] &&
  checkDirect D a [true,true] .b [true,false] &&
  checkDirect D a [true,false,true,false,false] .c [false,true,false,true,true] &&
  !(D.e (foldWord D.pre [true,false,true,true] a)).good &&
  checkThen (D.e (foldWord D.pre [false,true] a)) (D.e a)
    (fun p u => D.scan p u [false,true]) &&
  checkThen (D.e (foldWord D.pre [true,false,true,false,true] a)) (D.e a)
    (fun p u => D.scan p u [false,false,true,true,false]) &&
  (match v with
    | .RA => checkDirect D a [true,false,false] .a [true,false,true]
    | .RD => checkDirect D a [true,false,false] .b [true,false,true]
    | .LB => checkThen (D.e (foldWord D.pre [true,false,false] a)) (D.e a)
        (fun p u => D.scan p u [true,true,false]))

def checkSection {n : Nat} (D : FiniteExitData n) (a : Fin n) : Bool :=
  let c := D.e (D.pre false a)
  !D.sec a || (c.good && allOutput (fun p u => !c.post p u ||
    D.sec (normalClass D.pre p u)))

def checkFinite {n : Nat} (v : Variant) (D : FiniteExitData n) : Bool :=
  (D.pre false D.empty == D.empty) &&
  allClass (checkExit v D) &&
  allClass (fun a => allPhase (fun p => continuations.all (checkScan D p a))) &&
  allClass (checkSection D)

theorem checkDirect_sound {n : Nat} {D : FiniteExitData n} {a : Fin n}
    {W : List Bool} {p : Phase} {U : List Bool} (h : checkDirect D a W p U = true)
    (hg : (D.e (foldWord D.pre W a)).good = true) :
    (D.e (foldWord D.pre W a)).post p (foldWord D.pre U a) = true := by
  simpa [checkDirect,hg] using h

theorem scanCheck_all {n : Nat} {D : FiniteExitData n}
    (h : allClass (fun a => allPhase (fun p => continuations.all (checkScan D p a))) = true)
    (p : Phase) (a : Fin n) (P : List Bool) : checkScan D p a P = true := by
  by_cases hm : P ∈ continuations
  · exact List.all_eq_true.mp (allPhase_sound (allClass_sound h a) p) P hm
  · cases p <;> cases P with
    | nil => simp [checkScan,FiniteExitData.scan,hm,dead]
    | cons b P =>
      cases b <;> simp [checkScan,checkRef,checkThen,FiniteExitData.scan,hm,dead]

/-- Reflection of a finite table. No computation outside the kernel is trusted. -/
def FiniteExitData.toAlgebra {n : Nat} (v : Variant) (D : FiniteExitData n)
    (h : checkFinite v D = true) : ExitAlgebra v (Fin n) := by
  have h' := h
  simp only [checkFinite,Bool.and_eq_true,beq_iff_eq] at h'
  obtain ⟨⟨⟨hz,he⟩,hs⟩,hc⟩ := h'
  have hex := fun a => allClass_sound he a
  have hsc := scanCheck_all hs
  refine {
    empty := D.empty, pre := D.pre, zero_empty := hz,
    e := fun a => (D.e a).prop, s := fun p a P => (D.scan p a P).prop,
    sec := fun a => D.sec a = true,
    e00 := ?_, e11 := ?_, e10100 := ?_, e100RA := ?_, e100RD := ?_, e1011 := ?_,
    eX := ?_, eJ := ?_, eLB := ?_, snil := ?_, sa0 := ?_, sa1 := ?_, sc0 := ?_,
    sb := ?_, sc1 := ?_, secStep := ?_ }
  · intro a hgood
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true] at hh
    exact checkDirect_sound hh.1.1.1.1.1.1 hgood
  · intro a hgood
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true] at hh
    exact checkDirect_sound hh.1.1.1.1.1.2 hgood
  · intro a hgood
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true] at hh
    exact checkDirect_sound hh.1.1.1.1.2 hgood
  · intro hv a hgood
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true,hv] at hh
    exact checkDirect_sound hh.2 hgood
  · intro hv a hgood
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true,hv] at hh
    exact checkDirect_sound hh.2 hgood
  · intro a hgood
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true] at hh
    have hj := hh.1.1.1.2
    change (D.e (foldWord D.pre [true,false,true,true] a)).good = true at hgood
    simp only [fold_cons,fold_nil] at hgood
    simp [hgood] at hj
  · intro a
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true] at hh
    exact checkThen_sound hh.1.1.2
  · intro a
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true] at hh
    exact checkThen_sound hh.1.2
  · intro hv a
    have hh := hex a
    simp only [checkExit,Bool.and_eq_true,hv] at hh
    exact checkThen_sound hh.2
  · intro p a hg
    have hh := hsc p a []
    change (D.scan p a []).good = true at hg
    change (D.scan p a []).post p a = true
    cases p <;> simpa [checkScan,hg] using hh
  · intro a P
    exact checkRef_sound (hsc .a a (false::P))
  · intro a P
    exact checkRef_sound (hsc .a a (true::P))
  · intro a P
    exact checkRef_sound (hsc .c a (false::P))
  · intro b a P
    cases b with
    | false => exact checkThen_sound (hsc .b a (false::P))
    | true => exact checkThen_sound (hsc .b a (true::P))
  · intro a P
    exact checkThen_sound (hsc .c a (true::P))
  · intro a hgood
    have hh := allClass_sound hc a
    change D.sec a = true at hgood
    simp [checkSection,hgood] at hh
    refine ⟨hh.1,?_⟩
    intro p u hp
    change (D.e (D.pre false a)).post p u = true at hp
    have hh' := allOutput_sound hh.2 p u
    simpa [hp] using hh'

theorem finite_seed_A {n : Nat} (v : Variant) (D : FiniteExitData n)
    (h : checkFinite v D = true)
    (hs : D.sec (foldWord D.pre [true,true,false,true,false,true] D.empty) = true)
    (t : Nat) : ∃ c, run v t (blank A)=some c :=
  algebra_seed_A (D.toAlgebra v h) hs t

theorem finite_seed_B {n : Nat} (v : Variant) (D : FiniteExitData n)
    (h : checkFinite v D = true)
    (hs : D.sec (foldWord D.pre [true,true,false,true] D.empty) = true)
    (t : Nat) : ∃ c, iter (stepWith (mirrorTable v)) t (blank A)=some c :=
  algebra_seed_B (D.toAlgebra v h) hs t

#print axioms FiniteExitData.toAlgebra
#print axioms finite_seed_A
#print axioms finite_seed_B
end BB6.Agent43.PairedGapSweep
