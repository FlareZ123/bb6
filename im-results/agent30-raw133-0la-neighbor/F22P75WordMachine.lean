import F22P75WordCore
import F02CorrelatedProof
namespace BB6.Agent10F22WordMachine75
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22Word75
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def parent : PartialMachine := forgetHaltRows (literal [
    some ⟨true,true,1⟩, some ⟨false,false,5⟩,
    some ⟨true,true,2⟩, some ⟨false,true,0⟩,
    some ⟨false,true,3⟩, some ⟨false,true,3⟩,
    some ⟨true,false,4⟩, some ⟨false,true,5⟩,
    some ⟨false,false,0⟩, none,
    some ⟨true,false,0⟩, some ⟨true,true,4⟩])

def C (L R : W) : Z0 := ⟨0,false::L,R⟩
def A (L R : W) : Z0 := ⟨0,true::L,R⟩

theorem stop0b0 (b : Bool) (L R : W) :
    run0 parent 8 (C L (false::b::false::R)) =
      some (A L (false::false::true::R)) := by cases b <;> rfl
theorem stop11 (L R : W) :
    run0 parent 4 (C L (true::true::R)) =
      some (A L (true::false::R)) := by rfl
theorem push10 (L R : W) :
    run0 parent 2 (C L (true::false::R)) =
      some (C (false::true::L) R) := by rfl
theorem pop10 (L R : W) :
    run0 parent 2 (A (false::true::L) R) =
      some (A L (true::false::R)) := by rfl
theorem push0b10 (b : Bool) (L R : W) :
    run0 parent 5 (C L (false::b::true::false::R)) =
      some (C (false::true::true::L) (true::R)) := by cases b <;> rfl
theorem pop010 (L R : W) :
    run0 parent 5 (A (false::true::true::L) R) =
      some (A L (false::true::false::R)) := by rfl
theorem push0b110 (b : Bool) (L R : W) :
    run0 parent 10 (C L (false::b::true::true::false::R)) =
      some (C (false::true::true::true::L) (false::R)) := by cases b <;> rfl
theorem pop0010 (L R : W) :
    run0 parent 8 (A (false::true::true::true::L) R) =
      some (A L (false::false::true::false::R)) := by rfl

theorem T0b0 (b : Bool) (R : W) :
    T (false::b::false::R) = some (false::false::true::R) := by
  change eval .s ([false,b,false]++R) = _
  rw [eval_append]
  change (eval .copy R).map ([false,false,true]++·) = _
  rw [eval_copy]; rfl
theorem T11 (R : W) : T (true::true::R) = some (true::false::R) := by
  change eval .s ([true,true]++R) = _
  rw [eval_append]
  change (eval .copy R).map ([true,false]++·) = _
  rw [eval_copy]; rfl
theorem T10 (R : W) : T (true::false::R) = (T R).map ([true,false]++·) := by
  change eval .s ([true,false]++R) = _
  rw [eval_append]; rfl
theorem T0b10 (b : Bool) (R : W) : T (false::b::true::false::R) =
    (T (true::R)).map ([false,true,false]++·) := by
  change eval .s ([false,b,true,false]++R) = (eval .s ([true]++R)).map _
  rw [eval_append,eval_append]
  change (eval .o R).map ([false,true,false]++·) = ((eval .o R).map ([]++·)).map ([false,true,false]++·)
  cases eval .o R <;> rfl
theorem T0b110 (b : Bool) (R : W) : T (false::b::true::true::false::R) =
    (T (false::R)).map ([false,false,true,false]++·) := by
  change eval .s ([false,b,true,true,false]++R) = (eval .s ([false]++R)).map _
  rw [eval_append,eval_append]
  change (eval .z R).map ([false,false,true,false]++·) = ((eval .z R).map ([]++·)).map ([false,false,true,false]++·)
  cases eval .z R <;> rfl
theorem T0b111 (b : Bool) (R : W) : T (false::b::true::true::true::R) = none := by
  change eval .s ([false,b,true,true,true]++R) = _
  rw [eval_append]; change (eval .fail R).map _ = _
  rw [eval_fail]; rfl

theorem word_live (w v L : W) (h : T w = some v) :
    Live parent (C L w) (A L v) := by
  match w with
  | [] =>
    have hv : v = [false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=8) (by decide) (by rfl)
  | [false] =>
    have hv : v = [false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=8) (by decide) (by rfl)
  | [true] =>
    have hv : v = [true,false,false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=12) (by decide) (by rfl)
  | [false,b] =>
    have hv : v = [false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=8) (by decide) (by cases b <;> rfl)
  | [false,b,true] =>
    have hv : v = [false,true,false,true,false,false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=22) (by decide) (by cases b <;> rfl)
  | [false,b,true,true] =>
    have hv : v = [false,false,true,false,false,false,true] := Option.some.inj h.symm
    subst v
    exact live_exact _ (n:=26) (by decide) (by cases b <;> rfl)
  | false::b::false::R =>
    rw [T0b0] at h
    cases h
    exact live_exact _ (by decide) (stop0b0 b L R)
  | true::true::R =>
    rw [T11] at h
    cases h
    exact live_exact _ (by decide) (stop11 L R)
  | true::false::R =>
    rw [T10] at h
    cases ht : T R with
    | none => simp [ht] at h
    | some u =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst v
      have g := word_live R u (false::true::L) ht
      exact live_prefix _ (push10 L R) (live_trans _ g (live_exact _ (by decide) (pop10 L u)))
  | false::b::true::false::R =>
    rw [T0b10] at h
    cases ht : T (true::R) with
    | none => simp [ht] at h
    | some u =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst v
      have g := word_live (true::R) u (false::true::true::L) ht
      exact live_prefix _ (push0b10 b L R) (live_trans _ g (live_exact _ (by decide) (pop010 L u)))
  | false::b::true::true::false::R =>
    rw [T0b110] at h
    cases ht : T (false::R) with
    | none => simp [ht] at h
    | some u =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst v
      have g := word_live (false::R) u (false::true::true::true::L) ht
      exact live_prefix _ (push0b110 b L R) (live_trans _ g (live_exact _ (by decide) (pop0010 L u)))
  | false::b::true::true::true::R => simp [T0b111] at h
termination_by w.length
decreasing_by all_goals (simp_wf <;> omega)

def p01 : W := [false,true]
def p10 : W := [true,false]
def sec (n : Nat) (w : W) : Z0 := C [] (rep p10 (n+1) ++ w)

-- The blank-root sec is A at the left of 010(10)^n w.
-- We use the virtual A0 after crossing its first 01; its left stack
-- contains one initial 01, plus n transferred 10 blocks.

theorem pushN (n : Nat) (L R : W) :
    run0 parent (2*n) (C L (rep p10 n++R)) =
      some (C (rep p01 n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (push10 L (rep p10 n++R)) (ih (p01++L))
    rw [show 2+2*n=2*(n+1) by omega] at h
    change run0 parent (2*(n+1)) (C L (rep p10 (n+1)++R)) = some (C (rep p01 n++(p01++L)) R) at h
    rw [← List.append_assoc,rep_snoc] at h
    exact h

theorem popN (n : Nat) (L R : W) :
    run0 parent (2*n) (A (rep p01 n++L) R) =
      some (A L (rep p10 n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (pop10 (rep p01 n++L) R) (ih (p10++R))
    rw [show 2+2*n=2*(n+1) by omega] at h
    change run0 parent (2*(n+1)) (A (rep p01 (n+1)++L) R) = some (A L (rep p10 n++(p10++R))) at h
    rw [← List.append_assoc,rep_snoc] at h
    exact h

theorem turn (R : W) :
    Live parent (A [] R) (C [] (true::false::R)) := by
  refine ⟨2,⟨0,[],true::false::R⟩,by decide,?_,?_⟩
  · rfl
  · exact ⟨rfl,stack_blank 1,stack_refl _⟩

theorem section_live (n : Nat) (w v : W) (h : T w = some v) :
    Live parent (sec n w) (sec (n+1) v) := by
  have h1 := pushN (n+1) [] w
  have h2 := word_live w v (rep p01 (n+1)) h
  have h3 := popN (n+1) [] v
  have h4 := turn (rep p10 (n+1)++v)
  simp only [List.append_nil] at h1 h3
  have g : Live parent (sec n w) (A [] (rep p10 (n+1)++v)) :=
    live_prefix _ h1 (live_trans _ h2 (live_exact _ (by omega) h3))
  have h4' : Live parent (A [] (rep p10 (n+1)++v)) (sec (n+1) v) := by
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

theorem progress (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv z' := by
  obtain ⟨n,w,hw,he⟩ := h
  obtain ⟨v,hv,hs⟩ := safe_step w hw
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (section_live n w v hv) (z_symm he)
  exact ⟨k,z',hk,hr,n+1,v,hs,hz⟩

def entryZ : Z0 := ⟨0,[],[true,false,false,false,true]⟩
theorem entry : run0 parent 10 ⟨0,[],[]⟩ =
    some entryZ := by rfl

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section parent Inv 10 _ (entry) ?_ (progress) m hm
  exact ⟨0,[false,false,true],arbitrary_iterate,⟨rfl,stack_blank 1,stack_refl _⟩⟩

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms word_live
#print axioms never
#print axioms cover
end BB6.Agent10F22WordMachine75
