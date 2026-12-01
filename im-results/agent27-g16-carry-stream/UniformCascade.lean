import OrbitInvariant
import FiveWindow
import BlockFactorization

namespace Agent27.G16

/-! Uniform nonnegative local transducer. The only undefined local update
is a zero-valued carry entering a zero-valued virgin layer. It agrees
with ordinary on all existing ordinary digits and with top expansion
on the zero-padded suffix. -/

def uniformOrd (x : Nat) : Signal → Option (Nat × Signal)
  | .quiet => some (x,.quiet)
  | .add n => some (x+n,.quiet)
  | .carry c =>
    let u := x+c
    if u=0 then none
    else if u%2=0 then some (u/2+1,.carry (u/2-1))
    else some ((u+7)/2,.add ((u+1)/2))

theorem uniformOrd_agree (x : Nat) (e : Signal) (hx : 2≤x) :
    uniformOrd x e = some (ordinary x e) := by
  cases e with
  | quiet => rfl
  | add n => rfl
  | carry c =>
    have hz : x+c≠0 := by omega
    by_cases h : (x+c)%2=0
    · have h' : (x+c-2)%2=0 := by omega
      simp [uniformOrd,ordinary,hz,h,h'] <;> omega
    · have h' : (x+c-2)%2≠0 := by omega
      simp [uniformOrd,ordinary,hz,h,h'] <;> omega

theorem uniformOrd_none (x : Nat) (e : Signal) :
    uniformOrd x e=none ↔ x=0 ∧ e=.carry 0 := by
  cases e with
  | quiet => simp [uniformOrd]
  | add n => simp [uniformOrd]
  | carry c =>
    by_cases h : x+c=0
    · have hx : x=0 := by omega
      have hc : c=0 := by omega
      simp [uniformOrd,h,hx,hc]
    · by_cases he : (x+c)%2=0
      · simp [uniformOrd,h,he] <;> omega
      · simp [uniformOrd,h,he] <;> omega

theorem uniformOrd_pos (x : Nat) (e : Signal) (hx : 0<x) :
    ∃ y z, uniformOrd x e=some (y,z) ∧ 0<y := by
  cases e with
  | quiet => exact ⟨x,.quiet,rfl,hx⟩
  | add n => exact ⟨x+n,.quiet,rfl,by omega⟩
  | carry c =>
    have hz : x+c≠0 := by omega
    by_cases he : (x+c)%2=0
    · exact ⟨(x+c)/2+1,.carry ((x+c)/2-1),
        by simp [uniformOrd,hz,he] <;> omega,by omega⟩
    · exact ⟨(x+c+7)/2,.add ((x+c+1)/2),
        by simp [uniformOrd,hz,he] <;> omega,by omega⟩

-- Activate as many initially zero layers as the current carry requires.
-- The fuel bounds only the finite zero suffix, not the existing stack.
def zeroTail : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | f+1,p =>
    if p=0 then none
    else if p%2=0 then
      (zeroTail f (p/2-1)).map (fun s => (p/2+1)::s)
    else some [(p+7)/2,(p+1)/2]

theorem odd_nonhit (p : Nat) (h : p%2≠0) : NonhitP p := by
  intro k hk
  cases k with
  | zero => omega
  | succ k => rw [Nat.pow_succ] at hk; omega

theorem half_power_iff (p : Nat) (hp : 0<p) (he : p%2=0) :
    (∃ k : Nat, p+2=2^k) ↔ (∃ k : Nat, p/2-1+2=2^k) := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨k,?_⟩
      rw [Nat.pow_succ] at hk
      omega
  · rintro ⟨k,hk⟩
    refine ⟨k+1,?_⟩
    rw [Nat.pow_succ]
    omega

theorem top_fuel_stable (f g p : Nat) (hf : p≤f) (hg : p≤g)
    (hs : NonhitP p) : top f p=top g p := by
  induction f generalizing g p with
  | zero => have hp := nonhit_positive p hs; omega
  | succ f ih =>
    cases g with
    | zero => have hp := nonhit_positive p hs; omega
    | succ g =>
      by_cases he : p%2=0
      · have h := ih g (p/2-1) (by omega) (by omega) (nonhit_half p hs he)
        simp [top,he,h]
      · simp [top,he]

theorem zeroTail_safe (f p : Nat) (hf : p≤f) (hs : NonhitP p) :
    zeroTail f p=some (top f p) := by
  induction f generalizing p with
  | zero => have hp := nonhit_positive p hs; omega
  | succ f ih =>
    have hp := nonhit_positive p hs
    have hz : p≠0 := by omega
    by_cases he : p%2=0
    · have h := ih (p/2-1) (by omega) (nonhit_half p hs he)
      simp [zeroTail,top,hz,he,h]
    · have h : (p+7)/2=(p+1)/2+3 := by omega
      simp [zeroTail,top,hz,he,h]

theorem zeroTail_hit (f p : Nat) (hf : p≤f)
    (hs : ∃ k : Nat, p+2=2^k) : zeroTail f p=none := by
  induction f generalizing p with
  | zero => rfl
  | succ f ih =>
    by_cases hz : p=0
    · simp [zeroTail,hz]
    · have hp : 0<p := by omega
      by_cases he : p%2=0
      · have h := ih (p/2-1) (by omega) ((half_power_iff p hp he).mp hs)
        simp [zeroTail,hz,he,h]
      · obtain ⟨k,hk⟩ := hs
        exact False.elim (odd_nonhit p he k hk)

theorem zeroTail_none_iff (f p : Nat) (hf : p≤f) :
    zeroTail f p=none ↔ ∃ k : Nat, p+2=2^k := by
  constructor
  · intro h
    by_cases hn : ∃ k : Nat, p+2=2^k
    · exact hn
    · have hs : NonhitP p := by
        intro k hk
        exact hn ⟨k,hk⟩
      rw [zeroTail_safe f p hf hs] at h
      cases h
  · exact zeroTail_hit f p hf

def extendZero (fuel : Nat) : Signal → Option (List Nat)
  | .quiet => some []
  | .add n => some (if n=0 then [] else [n])
  | .carry c => zeroTail fuel c

def uniformStack (fuel : Nat) : List Nat → Signal → Option (List Nat)
  | [],e => extendZero fuel e
  | x::xs,e =>
    match uniformOrd x e with
    | none => none
    | some (y,z) => (uniformStack fuel xs z).map (fun ys => y::ys)

theorem uniformStack_quiet (fuel : Nat) (s : List Nat) :
    uniformStack fuel s .quiet=some s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [uniformStack,uniformOrd,ih]

theorem uniformStack_add (fuel x n : Nat) (xs : List Nat) :
    uniformStack fuel (x::xs) (.add n)=some ((x+n)::xs) := by
  simp [uniformStack,uniformOrd,uniformStack_quiet]

theorem uniformStack_single_carry (fuel x c : Nat) :
    uniformStack fuel [x] (.carry c)=zeroTail (fuel+1) (x+c) := by
  by_cases hz : x+c=0
  · simp [uniformStack,uniformOrd,zeroTail,hz]
  · have hn : ¬(x=0 ∧ c=0) := by omega
    by_cases he : (x+c)%2=0
    · simp [uniformStack,uniformOrd,zeroTail,hz,hn,he,extendZero]
    · have ha : (x+c+1)/2≠0 := by omega
      simp [uniformStack,uniformOrd,zeroTail,hz,hn,he,extendZero,ha]

def DriveSafe (s : List Nat) (e : Signal) : Prop :=
  ∀ p, (drive e s).2=some p → NonhitP p

theorem uniformStack_safe (fuel : Nat) (s : List Nat) (e : Signal)
    (hv : Valid s) (hs : DriveSafe s e)
    (hf : s.sum+signalMass e≤fuel) :
    uniformStack fuel s e=some (drive e s).1 := by
  induction s generalizing e with
  | nil => exact False.elim hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases e with
      | quiet => rfl
      | add n => rfl
      | carry c =>
        have hp : NonhitP (x+c) := hs (x+c) rfl
        have hpf : x+c≤fuel+1 := by simp [signalMass] at hf; omega
        rw [uniformStack_single_carry,zeroTail_safe _ _ hpf hp]
        rw [top_fuel_stable (fuel+1) (x+c) (x+c) hpf (Nat.le_refl _) hp]
        rfl
    | cons y ys =>
      have hval : 2≤x ∧ Valid (y::ys) := hv
      have hsafe : DriveSafe (y::ys) (ordinary x e).2 := by
        intro p hp
        apply hs p
        rw [drive_cons]
        exact hp
      have hbound : (y::ys).sum+signalMass (ordinary x e).2≤fuel := by
        have hm := ordinary_mass x e hval.1
        simp only [List.sum_cons] at hf ⊢
        omega
      have hrec := ih (ordinary x e).2 hval.2 hsafe hbound
      rw [drive_cons,uniformStack,uniformOrd_agree x e hval.1]
      change (uniformStack fuel (y::ys) (ordinary x e).2).map
        (fun zs => (ordinary x e).1::zs) = _
      rw [hrec]
      rfl

theorem uniformStack_hit (fuel : Nat) (s : List Nat) (e : Signal)
    (hv : Valid s) (hf : s.sum+signalMass e≤fuel)
    (hs : ∃ p k : Nat, (drive e s).2=some p ∧ p+2=2^k) :
    uniformStack fuel s e=none := by
  induction s generalizing e with
  | nil => exact False.elim hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases e with
      | quiet => simp [drive] at hs
      | add n => simp [drive] at hs
      | carry c =>
        obtain ⟨p,k,hp,hk⟩ := hs
        have he : x+c=p := Option.some.inj hp
        have hpf : x+c≤fuel+1 := by simp [signalMass] at hf; omega
        rw [uniformStack_single_carry]
        exact zeroTail_hit _ _ hpf ⟨k,by simpa [he] using hk⟩
    | cons y ys =>
      have hval : 2≤x ∧ Valid (y::ys) := hv
      have hhit : ∃ p k : Nat,
          (drive (ordinary x e).2 (y::ys)).2=some p ∧ p+2=2^k := by
        simpa only [drive_cons] using hs
      have hbound : (y::ys).sum+signalMass (ordinary x e).2≤fuel := by
        have hm := ordinary_mass x e hval.1
        simp only [List.sum_cons] at hf ⊢
        omega
      have hrec := ih (ordinary x e).2 hval.2 hbound hhit
      rw [uniformStack,uniformOrd_agree x e hval.1]
      change (uniformStack fuel (y::ys) (ordinary x e).2).map
        (fun zs => (ordinary x e).1::zs) = none
      rw [hrec]
      rfl

theorem uniformStack_none_iff (fuel : Nat) (s : List Nat) (e : Signal)
    (hv : Valid s) (hf : s.sum+signalMass e≤fuel) :
    uniformStack fuel s e=none ↔
      ∃ p k : Nat, (drive e s).2=some p ∧ p+2=2^k := by
  constructor
  · intro h
    by_cases hn : ∃ p k : Nat, (drive e s).2=some p ∧ p+2=2^k
    · exact hn
    · have hs : DriveSafe s e := by
        intro p hp k hk
        exact hn ⟨p,k,hp,hk⟩
      rw [uniformStack_safe fuel s e hv hs hf] at h
      cases h
  · exact uniformStack_hit fuel s e hv hf

theorem source_uniform_hit_iff (a b fuel : Nat) (xs : List Nat)
    (hv : Valid (a::b::xs)) (hf : (a::b::xs).sum+8≤fuel) :
    uniformStack fuel (a::b::xs) (.carry 4)=none ↔
      ∃ p k : Nat, sourceTopP (a::b::xs)=some p ∧ p+2=2^k := by
  rw [uniformStack_none_iff fuel (a::b::xs) (.carry 4) hv
    (by simpa [signalMass] using hf)]
  simp only [source_drive]

-- A fixed positive layer can never fail, regardless of its future inputs.
def runUniform : Nat → List Signal → Option (Nat × List Signal)
  | x,[] => some (x,[])
  | x,e::es =>
    match uniformOrd x e with
    | none => none
    | some (y,z) =>
      (runUniform y es).map (fun r => (r.1,z::r.2))

theorem runUniform_pos (x : Nat) (w : List Signal) (hx : 0<x) :
    ∃ y z, runUniform x w=some (y,z) ∧ 0<y := by
  induction w generalizing x with
  | nil => exact ⟨x,[],rfl,hx⟩
  | cons e es ih =>
    obtain ⟨y,z,hy,hyp⟩ := uniformOrd_pos x e hx
    obtain ⟨q,r,hq,hqp⟩ := ih y hyp
    exact ⟨q,z::r,by simp [runUniform,hy,hq],hqp⟩

def firstActivation : List Signal → Option Signal
  | [] => none
  | .quiet::es => firstActivation es
  | .add 0::es => firstActivation es
  | e::es => some e

theorem runUniform_zero_iff (w : List Signal) :
    runUniform 0 w=none ↔ firstActivation w=some (.carry 0) := by
  induction w with
  | nil => simp [runUniform,firstActivation]
  | cons e es ih =>
    cases e with
    | quiet =>
      cases hr : runUniform 0 es with
      | none => simpa [runUniform,uniformOrd,firstActivation,hr] using ih
      | some r => simpa [runUniform,uniformOrd,firstActivation,hr] using ih
    | add n =>
      cases n with
      | zero =>
        cases hr : runUniform 0 es with
        | none => simpa [runUniform,uniformOrd,firstActivation,hr] using ih
        | some r => simpa [runUniform,uniformOrd,firstActivation,hr] using ih
      | succ n =>
        obtain ⟨q,r,hq,hqp⟩ := runUniform_pos (n+1) es (by omega)
        simp [runUniform,uniformOrd,firstActivation,hq]
    | carry c =>
      cases c with
      | zero => simp [runUniform,uniformOrd,firstActivation]
      | succ c =>
        by_cases he : (c+1)%2=0
        · obtain ⟨q,r,hq,hqp⟩ := runUniform_pos ((c+1)/2+1) es (by omega)
          simp [runUniform,uniformOrd,firstActivation,he,hq]
        · obtain ⟨q,r,hq,hqp⟩ := runUniform_pos ((c+1+7)/2) es (by omega)
          simp [runUniform,uniformOrd,firstActivation,he,hq]

end Agent27.G16

#print axioms Agent27.G16.runDrive_prefix
#print axioms Agent27.G16.zeroTail_none_iff
#print axioms Agent27.G16.source_uniform_hit_iff
#print axioms Agent27.G16.runUniform_zero_iff
