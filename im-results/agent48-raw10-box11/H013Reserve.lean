import H013RecoveryMixed

namespace H013Separator
open Mode

/-- A phase-independent pessimistic recovery budget, in F units.
Every counter is charged one call even if it is restored at F;
every doubler is charged as a first-child continuation. -/
def FrameKind.reserve (f : FrameKind) (s : Nat) : Nat :=
  match f with
  | .counter n | .sealed n => 2^n*(s-1)
  | .double => s/2
  | .pass => s-1

def reserveCapacity : List FrameKind → Nat → Nat
  | [],s => s
  | f::fs,s => f.reserve (reserveCapacity fs s)

/-- Zero-phase F capacity; unlike the reserve, this grants the
second-child rounding credit to every doubler. -/
def FrameKind.nominal (f : FrameKind) (s : Nat) : Nat :=
  match f with
  | .counter n | .sealed n => 2^n*s
  | .double => (s+1)/2
  | .pass => s

def nominalCapacity : List FrameKind → Nat → Nat
  | [],s => s
  | f::fs,s => f.nominal (nominalCapacity fs s)

theorem FrameKind.reserve_mono (f : FrameKind) {s t : Nat} (h : s≤t) :
    f.reserve s≤f.reserve t := by
  cases f <;> simp only [FrameKind.reserve]
  all_goals first | exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _) | omega

theorem FrameKind.nominal_mono (f : FrameKind) {s t : Nat} (h : s≤t) :
    f.nominal s≤f.nominal t := by
  cases f <;> simp only [FrameKind.nominal]
  all_goals first | exact Nat.mul_le_mul_left _ h | omega

theorem FrameKind.reserve_le_nominal (f : FrameKind) (s : Nat) :
    f.reserve s≤f.nominal s := by
  cases f <;> simp only [FrameKind.reserve,FrameKind.nominal]
  all_goals first | exact Nat.mul_le_mul_left _ (Nat.sub_le _ _) | omega

theorem reserveCapacity_mono (fs : List FrameKind) {s t : Nat} (h : s≤t) :
    reserveCapacity fs s≤reserveCapacity fs t := by
  induction fs with
  | nil => exact h
  | cons f fs ih => exact f.reserve_mono ih

theorem reserveCapacity_le_nominal (fs : List FrameKind) (s : Nat) :
    reserveCapacity fs s≤nominalCapacity fs s := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    exact Nat.le_trans (f.reserve_le_nominal _) (f.nominal_mono ih)

theorem reserveCapacity_zero (fs : List FrameKind) : reserveCapacity fs 0=0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [reserveCapacity,FrameKind.reserve,ih]

theorem reserve_tail_pos {f fs s} (h : 0<reserveCapacity (f::fs) s) :
    0<reserveCapacity fs s := by
  by_cases hp : 0<reserveCapacity fs s
  · exact hp
  · have hz : reserveCapacity fs s=0 := by omega
    cases f <;> simp [reserveCapacity,FrameKind.reserve,hz] at h

theorem reserveCapacity_append (fs gs : List FrameKind) (s : Nat) :
    reserveCapacity (fs++gs) s=reserveCapacity fs (reserveCapacity gs s) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [reserveCapacity,ih]

/-- Positive reserve rules out fractional nominal capacities at every
suffix. In particular every doubler acts on an even power of two. -/
theorem nominalCapacity_power (fs : List FrameKind) (w : Nat)
    (h : 0<reserveCapacity fs (2^w)) :
    ∃ n, nominalCapacity fs (2^w)=2^n := by
  induction fs with
  | nil => exact ⟨w,rfl⟩
  | cons f fs ih =>
    have hp := reserve_tail_pos h
    obtain ⟨n,hn⟩ := ih hp
    have hb := reserveCapacity_le_nominal fs (2^w)
    cases f with
    | counter k =>
      exact ⟨k+n,by simp [nominalCapacity,FrameKind.nominal,hn,Nat.pow_add]⟩
    | sealed k =>
      exact ⟨k+n,by simp [nominalCapacity,FrameKind.nominal,hn,Nat.pow_add]⟩
    | pass => exact ⟨n,hn⟩
    | double =>
      change 0<reserveCapacity fs (2^w)/2 at h
      cases n with
      | zero => simp at hn; omega
      | succ n =>
        refine ⟨n,?_⟩
        simp only [nominalCapacity,FrameKind.nominal,hn,Nat.pow_succ]
        omega

/-- Doubling the fresh bottom budget splits exactly into the old
pessimistic reserve and the full zero-phase capacity. This identity
is conditional only on the reserve being positive, not on depth,
frame phases, or the sizes of individual radices. -/
theorem reserveCapacity_double (fs : List FrameKind) (w : Nat)
    (h : 0<reserveCapacity fs (2^w)) :
    reserveCapacity fs (2^(w+1))=
      nominalCapacity fs (2^w)+reserveCapacity fs (2^w) := by
  induction fs with
  | nil => simp [reserveCapacity,nominalCapacity,Nat.pow_succ]; omega
  | cons f fs ih =>
    have hp := reserve_tail_pos h
    have he := ih hp
    have hb := reserveCapacity_le_nominal fs (2^w)
    obtain ⟨n,hn⟩ := nominalCapacity_power fs w hp
    cases f with
    | counter k =>
      simp only [reserveCapacity,nominalCapacity,FrameKind.reserve,FrameKind.nominal,he]
      rw [show nominalCapacity fs (2^w)+reserveCapacity fs (2^w)-1=
        nominalCapacity fs (2^w)+(reserveCapacity fs (2^w)-1) by omega,Nat.mul_add]
    | sealed k =>
      simp only [reserveCapacity,nominalCapacity,FrameKind.reserve,FrameKind.nominal,he]
      rw [show nominalCapacity fs (2^w)+reserveCapacity fs (2^w)-1=
        nominalCapacity fs (2^w)+(reserveCapacity fs (2^w)-1) by omega,Nat.mul_add]
    | pass =>
      simp only [reserveCapacity,nominalCapacity,FrameKind.reserve,FrameKind.nominal,he]
      omega
    | double =>
      change 0<reserveCapacity fs (2^w)/2 at h
      cases n with
      | zero => simp at hn; omega
      | succ n =>
        simp only [reserveCapacity,nominalCapacity,FrameKind.reserve,FrameKind.nominal,he,hn]
        simp only [Nat.pow_succ]
        omega

theorem extendedSize_nominal (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) :
    extendedSize fs bs≤nominalCapacity (fs.map ExtendedFrame.kind) (2^(bs.length-1)) := by
  induction fs with
  | nil =>
    have hf := (extendedSafeLimit_iff [] bs (extendedSafeLimit [] bs)).2 (Nat.le_refl _)
    change bval bs+2*extendedSafeLimit [] bs<2^bs.length at hf
    have he : 2^bs.length=2^(bs.length-1)*2 := by
      exact (congrArg (fun x : Nat => 2^x) (show bs.length=bs.length-1+1 by omega)).trans (Nat.pow_succ 2 (bs.length-1))
    rw [he] at hf
    simp only [nominalCapacity,List.map_nil,extendedSize]
    omega
  | cons f fs ih =>
    cases f with
    | counter xs =>
      have he := extendedSize_counter xs fs bs
      simp only [List.map_cons,ExtendedFrame.kind,nominalCapacity,FrameKind.nominal]
      exact Nat.le_trans (show extendedSize (.counter xs::fs) bs≤2^xs.length*extendedSize fs bs by omega)
        (Nat.mul_le_mul_left _ ih)
    | sealed xs =>
      have he := extendedSize_sealed xs fs bs
      simp only [List.map_cons,ExtendedFrame.kind,nominalCapacity,FrameKind.nominal]
      exact Nat.le_trans (show extendedSize (.sealed xs::fs) bs≤2^xs.length*extendedSize fs bs by omega)
        (Nat.mul_le_mul_left _ ih)
    | double =>
      rw [extendedSize_double]
      simp only [List.map_cons,ExtendedFrame.kind,nominalCapacity,FrameKind.nominal]
      omega
    | pass =>
      simpa [extendedSize_pass,ExtendedFrame.kind,nominalCapacity,FrameKind.nominal] using ih

/-- Candidate global invariant for A4 roots of the ordinary grammar.
This is now inductive on every nonexceptional A pair. -/
def ReserveInvariant (fs : List ExtendedFrame) (bs : List Bool) : Prop :=
  0<bs.length ∧ bval bs%2=0 ∧
  extendedSize fs bs≤reserveCapacity (fs.map ExtendedFrame.kind) (2^bs.length)

theorem ReserveInvariant.of_fresh {fs : List ExtendedFrame} {bs : List Bool}
    (hw : 0<bs.length) (he : bval bs%2=0)
    (h : 0<reserveCapacity (fs.map ExtendedFrame.kind) (2^(bs.length-1))) :
    ReserveInvariant fs bs := by
  refine ⟨hw,he,?_⟩
  have H := reserveCapacity_double (fs.map ExtendedFrame.kind) (bs.length-1) h
  rw [show bs.length-1+1=bs.length by omega] at H
  have hb := extendedSize_nominal fs bs hw
  omega

/-- Absorb the whole alternating A prefix into the F frame word.
A normal A pair consumes one whole-network F call and then prepends
a doubler, so its remaining capacity is halved exactly. -/
theorem reserve_A_ordinary (fs : List ExtendedFrame) (bs : List Bool)
    (h : ReserveInvariant fs bs) (hf : 1<extendedSize fs bs) :
    ∃ gs cs K, ReserveInvariant gs cs ∧
      extendedSize gs cs=extendedSize fs bs/2 ∧
      Path K ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
        ⟨A,4::extendedWord gs (1::bitsL cs),[]⟩ := by
  obtain ⟨hw,he,hr⟩ := h
  have hfit : bval bs+2*extendedDemand fs 1<2^bs.length :=
    (extendedSafeLimit_iff fs bs 1).2 (by unfold extendedSize at hf; omega)
  obtain ⟨fs',cs,k,hu,hl,hv,hk,hiter⟩ :=
    extended_binary_range fs 1 bs [] (by simp [GoodWord]) hfit
  have hsub := hu.capacity_sub hl hv
  have hc : extendedSize (.double::fs') cs=extendedSize fs bs/2 := by
    rw [extendedSize_double]
    unfold extendedSize
    omega
  have hinv : ReserveInvariant (.double::fs') cs := by
    refine ⟨by omega,by omega,?_⟩
    rw [hc]
    simp only [List.map_cons,ExtendedFrame.kind,reserveCapacity,FrameKind.reserve,hu.same_kind,hl]
    omega
  have hg := extended_good fs (good_append (L := [1]) (by simp [GoodWord,allowed]) (bits_good bs))
  have H := A_pair_of_FIter 0 k (by simpa using hiter) hg
  exact ⟨.double::fs',cs,_,hinv,hc,by simpa [aWord,pairs,extendedWord] using H⟩

/-- Pending token order is inner-to-outer. Its conservative budget is
the structural reserve of the original frame word, reversed back. -/
def tokenReserve (ts : List ExtendedToken) (s : Nat) : Nat :=
  reserveCapacity (ts.map ExtendedToken.kind).reverse s

theorem tokenReserve_cons (t : ExtendedToken) (ts : List ExtendedToken) (s : Nat) :
    tokenReserve (t::ts) s=tokenReserve ts (t.kind.reserve s) := by
  simp [tokenReserve,List.reverse_cons,reserveCapacity_append,reserveCapacity]

theorem fRecoverySize_ge_reserve (ts : List ExtendedToken) (s : Nat) :
    tokenReserve ts s≤fRecoverySize ts s := by
  induction ts generalizing s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [tokenReserve_cons]
    cases t with
    | counter n =>
      exact Nat.le_trans (reserveCapacity_mono _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
        (ih (2^n*s))
    | sealed n =>
      exact Nat.le_trans (reserveCapacity_mono _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
        (ih (2^n*s))
    | first => exact ih (s/2)
    | second =>
      exact Nat.le_trans (reserveCapacity_mono _ (show s/2≤(s+1)/2 by omega)) (ih ((s+1)/2))
    | pass =>
      exact Nat.le_trans (reserveCapacity_mono _ (Nat.sub_le _ _)) (ih s)

#print axioms reserveCapacity_double
#print axioms ReserveInvariant.of_fresh
#print axioms reserve_A_ordinary
#print axioms fRecoverySize_ge_reserve

end H013Separator
