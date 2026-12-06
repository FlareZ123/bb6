import F22P66WordCore
import F02CorrelatedProof
namespace BB6.Agent10F22WordMachines
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22Word
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def parent (alt : Bool) : PartialMachine := forgetHaltRows (literal [
    some ⟨true,true,1⟩, some ⟨false,false,5⟩,
    some ⟨true,true,2⟩, some ⟨false,true,0⟩,
    some ⟨false,true,3⟩, some ⟨false,true,5⟩,
    some ⟨true,false,4⟩, (if alt then some ⟨true,true,1⟩ else some ⟨false,true,4⟩),
    some ⟨false,false,0⟩, none,
    some ⟨true,false,0⟩, some ⟨true,true,4⟩])

def C (L R : W) : Z0 := ⟨0,false::L,R⟩
def A (L R : W) : Z0 := ⟨0,true::L,R⟩

theorem stop000 (alt : Bool) (L R : W) :
    run0 (parent alt) 8 (C L (false::false::false::R)) =
      some (A L (false::false::true::R)) := by cases alt <;> rfl
theorem stop0110 (alt : Bool) (L R : W) :
    run0 (parent alt) 10 (C L (false::true::true::false::R)) =
      some (A L (false::true::false::false::R)) := by cases alt <;> rfl
theorem stop11 (alt : Bool) (L R : W) :
    run0 (parent alt) 4 (C L (true::true::R)) =
      some (A L (true::false::R)) := by cases alt <;> rfl
theorem push10 (alt : Bool) (L R : W) :
    run0 (parent alt) 2 (C L (true::false::R)) =
      some (C (false::true::L) R) := by cases alt <;> rfl
theorem pop10 (alt : Bool) (L R : W) :
    run0 (parent alt) 2 (A (false::true::L) R) =
      some (A L (true::false::R)) := by cases alt <;> rfl
theorem push010 (alt : Bool) (L R : W) :
    run0 (parent alt) 4 (C L (false::true::false::R)) =
      some (C (true::true::L) (true::R)) := by cases alt <;> rfl
theorem pop00 (alt : Bool) (L R : W) :
    run0 (parent alt) 6 (A (true::true::L) R) =
      some (A L (false::false::R)) := by cases alt <;> rfl
theorem push0010 (L R : W) :
    run0 (parent false) 5 (C L (false::false::true::false::R)) =
      some (C (false::true::true::L) (false::R)) := by rfl
theorem splice0010 (L R : W) :
    run0 (parent true) 4 (C L (false::false::true::false::R)) =
      run0 (parent true) 1 (C (false::true::true::L) (false::R)) := by rfl
theorem pop010 (alt : Bool) (L R : W) :
    run0 (parent alt) 5 (A (false::true::true::L) R) =
      some (A L (false::true::false::R)) := by cases alt <;> rfl

theorem T000 (R : W) : T (false::false::false::R) = some (false::false::true::R) := by
  change eval .s ([false,false,false]++R) = _
  rw [eval_append]
  change (eval .copy R).map ([false,false,true]++·) = _
  rw [eval_copy]; rfl
theorem T0110 (R : W) : T (false::true::true::false::R) = some (false::true::false::false::R) := by
  change eval .s ([false,true,true,false]++R) = _
  rw [eval_append]
  change (eval .copy R).map ([false,true,false,false]++·) = _
  rw [eval_copy]; rfl
theorem T11 (R : W) : T (true::true::R) = some (true::false::R) := by
  change eval .s ([true,true]++R) = _
  rw [eval_append]
  change (eval .copy R).map ([true,false]++·) = _
  rw [eval_copy]; rfl
theorem T10 (R : W) : T (true::false::R) = (T R).map ([true,false]++·) := by
  change eval .s ([true,false]++R) = _
  rw [eval_append]; rfl
theorem T0010 (R : W) : T (false::false::true::false::R) =
    (T (false::R)).map ([false,true,false]++·) := by
  change eval .s ([false,false,true,false]++R) = (eval .s ([false]++R)).map _
  rw [eval_append,eval_append]
  change (eval .z R).map ([false,true,false]++·) = ((eval .z R).map ([]++·)).map ([false,true,false]++·)
  cases eval .z R <;> rfl
theorem T010 (R : W) : T (false::true::false::R) =
    (T (true::R)).map ([false,false]++·) := by
  cases R with
  | nil => rfl
  | cons b R =>
    cases b
    · change eval .s ([false,true,false,false]++R) = (eval .s ([true,false]++R)).map _
      rw [eval_append,eval_append]
      change (eval .s R).map ([false,false,true,false]++·) = ((eval .s R).map ([true,false]++·)).map ([false,false]++·)
      cases eval .s R <;> rfl
    · change eval .s ([false,true,false,true]++R) = (eval .s ([true,true]++R)).map _
      rw [eval_append,eval_append]
      change (eval .copy R).map ([false,false,true,false]++·) = ((eval .copy R).map ([true,false]++·)).map ([false,false]++·)
      cases eval .copy R <;> rfl
theorem T0011 (R : W) : T (false::false::true::true::R) = none := by
  change eval .s ([false,false,true,true]++R) = _
  rw [eval_append]; change (eval .fail R).map _ = _
  rw [eval_fail]; rfl
theorem T0111 (R : W) : T (false::true::true::true::R) = none := by
  change eval .s ([false,true,true,true]++R) = _
  rw [eval_append]; change (eval .fail R).map _ = _
  rw [eval_fail]; rfl

theorem carry0010 (alt : Bool) (L R v : W)
    (h : Live (parent alt) (C (false::true::true::L) (false::R)) (A (false::true::true::L) v)) :
    Live (parent alt) (C L (false::false::true::false::R)) (A L (false::true::false::v)) := by
  have g : Live (parent alt) (C (false::true::true::L) (false::R)) (A L (false::true::false::v)) :=
    live_trans _ h (live_exact _ (by decide) (pop010 alt L v))
  cases alt
  · exact live_prefix _ (push0010 L R) g
  · exact live_splice _ (n:=3) (splice0010 L R) g

/-- Soundness of the partial word transducer for both exact one-hole tables.
The left stack L is arbitrary, so the carry recursion is not bounded. -/
theorem word_live (alt : Bool) (w v L : W) (h : T w = some v) :
    Live (parent alt) (C L w) (A L v) := by
  match w with
  | [] =>
    have hv : v = [false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=8) (by decide) (by cases alt <;> rfl)
  | [false] =>
    have hv : v = [false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=8) (by decide) (by cases alt <;> rfl)
  | [true] =>
    have hv : v = [true,false,false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=12) (by decide) (by cases alt <;> rfl)
  | [false,false] =>
    have hv : v = [false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=8) (by decide) (by cases alt <;> rfl)
  | [false,true] =>
    have hv : v = [false,false,true,false,false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=22) (by decide) (by cases alt <;> rfl)
  | [false,false,true] =>
    have hv : v = [false,true,false,false,false,true] := Option.some.inj h.symm
    subst v
    cases alt
    · exact live_exact _ (n:=18) (by decide) (by rfl)
    · exact live_exact _ (n:=16) (by decide) (by rfl)
  | [false,true,true] =>
    have hv : v = [false,true,false,false] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=10) (by decide) (by cases alt <;> rfl)
  | false::false::false::R =>
    rw [T000] at h
    cases h
    exact live_exact _ (by decide) (stop000 alt L R)
  | false::true::true::false::R =>
    rw [T0110] at h
    cases h
    exact live_exact _ (by decide) (stop0110 alt L R)
  | true::true::R =>
    rw [T11] at h
    cases h
    exact live_exact _ (by decide) (stop11 alt L R)
  | true::false::R =>
    rw [T10] at h
    cases ht : T R with
    | none => simp [ht] at h
    | some u =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst v
      have g := word_live alt R u (false::true::L) ht
      exact live_prefix _ (push10 alt L R) (live_trans _ g (live_exact _ (by decide) (pop10 alt L u)))
  | false::true::false::R =>
    rw [T010] at h
    cases ht : T (true::R) with
    | none => simp [ht] at h
    | some u =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst v
      have g := word_live alt (true::R) u (true::true::L) ht
      exact live_prefix _ (push010 alt L R) (live_trans _ g (live_exact _ (by decide) (pop00 alt L u)))
  | false::false::true::false::R =>
    rw [T0010] at h
    cases ht : T (false::R) with
    | none => simp [ht] at h
    | some u =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst v
      exact carry0010 alt L R u (word_live alt (false::R) u (false::true::true::L) ht)
  | false::false::true::true::R => simp [T0011] at h
  | false::true::true::true::R => simp [T0111] at h
termination_by w.length
decreasing_by all_goals (simp_wf <;> omega)

def p01 : W := [false,true]
def p10 : W := [true,false]
def sec (n : Nat) (w : W) : Z0 := C [] (rep p10 (n+1) ++ w)

-- The blank-root sec is A at the left of 010(10)^n w.
-- We use the virtual A0 after crossing its first 01; its left stack
-- contains one initial 01, plus n transferred 10 blocks.

theorem pushN (alt : Bool) (n : Nat) (L R : W) :
    run0 (parent alt) (2*n) (C L (rep p10 n++R)) =
      some (C (rep p01 n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (push10 alt L (rep p10 n++R)) (ih (p01++L))
    rw [show 2+2*n=2*(n+1) by omega] at h
    change run0 (parent alt) (2*(n+1)) (C L (rep p10 (n+1)++R)) = some (C (rep p01 n++(p01++L)) R) at h
    rw [← List.append_assoc,rep_snoc] at h
    exact h

theorem popN (alt : Bool) (n : Nat) (L R : W) :
    run0 (parent alt) (2*n) (A (rep p01 n++L) R) =
      some (A L (rep p10 n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (pop10 alt (rep p01 n++L) R) (ih (p10++R))
    rw [show 2+2*n=2*(n+1) by omega] at h
    change run0 (parent alt) (2*(n+1)) (A (rep p01 (n+1)++L) R) = some (A L (rep p10 n++(p10++R))) at h
    rw [← List.append_assoc,rep_snoc] at h
    exact h

theorem turn (alt : Bool) (R : W) :
    Live (parent alt) (A [] R) (C [] (true::false::R)) := by
  refine ⟨2,⟨0,[],true::false::R⟩,by decide,?_,?_⟩
  · cases alt <;> rfl
  · exact ⟨rfl,stack_blank 1,stack_refl _⟩

theorem section_live (alt : Bool) (n : Nat) (w v : W) (h : T w = some v) :
    Live (parent alt) (sec n w) (sec (n+1) v) := by
  have h1 := pushN alt (n+1) [] w
  have h2 := word_live alt w v (rep p01 (n+1)) h
  have h3 := popN alt (n+1) [] v
  have h4 := turn alt (rep p10 (n+1)++v)
  simp only [List.append_nil] at h1 h3
  have g : Live (parent alt) (sec n w) (A [] (rep p10 (n+1)++v)) :=
    live_prefix _ h1 (live_trans _ h2 (live_exact _ (by omega) h3))
  have h4' : Live (parent alt) (A [] (rep p10 (n+1)++v)) (sec (n+1) v) := by
    exact h4
  exact live_trans _ g h4'

def Safe (w : W) : Prop := ∀ n : Nat, ∃ v, iterate n w = some v

theorem safe_step (w : W) (h : Safe w) : ∃ v, T w = some v ∧ Safe v := by
  obtain ⟨v,hv⟩ := h 1
  have ht : T w = some v := by
    rw [iterate_succ] at hv
    cases h : T w with
    | none => simp [h] at hv
    | some u => simpa [h,iterate_zero] using hv
  refine ⟨v,ht,?_⟩
  intro n
  obtain ⟨u,hu⟩ := h (n+1)
  rw [iterate_succ,ht] at hu
  exact ⟨u,hu⟩

def Inv (z : Z0) : Prop := ∃ n w, Safe w ∧ ZEq z (sec n w)

theorem progress (alt : Bool) (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 (parent alt) k z = some z' ∧ Inv z' := by
  obtain ⟨n,w,hw,he⟩ := h
  obtain ⟨v,hv,hs⟩ := safe_step w hw
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (section_live alt n w v hv) (z_symm he)
  exact ⟨k,z',hk,hr,n+1,v,hs,hz⟩

def entryZ : Z0 := ⟨0,[],[true,false,false,false,true]⟩
theorem entry (alt : Bool) : run0 (parent alt) 10 ⟨0,[],[]⟩ =
    some entryZ := by cases alt <;> rfl

theorem never (alt : Bool) (m : Machine) (hm : compatible (parent alt) m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section (parent alt) Inv 10 _ (entry alt) ?_ (progress alt) m hm
  exact ⟨0,[false,false,true],arbitrary_iterate,⟨rfl,stack_blank 1,stack_refl _⟩⟩

theorem cover (alt : Bool) (B : Nat) : Cover (WeightedBound B) (parent alt) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never alt m hm)

#print axioms word_live
#print axioms never
#print axioms cover
end BB6.Agent10F22WordMachines
