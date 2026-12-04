import GapOrbit

namespace BB6Coverage.Agent46Gap

/-- Decoder time has a linear bound in the physical extent of its finite runs. -/
theorem decode_clock (a : First) (G : List Nat) (T : List Bool) :
    (decode a G T).1 ≤ a.val + 3*tailSpan T + 16 := by
  fun_induction decode a G T
  case case1 => simp [tailSpan,First.val]
  case case2 => simp [tailSpan,First.val]
  case case3 => simp [tailSpan,First.val]
  case case4 => simp [tailSpan] <;> omega
  case case5 => simp [tailSpan] <;> omega
  case case6 =>
    rename_i a G b T d ih
    change a.val+4+d.1 ≤ a.val+3*tailSpan (false::b::T)+16
    change d.1 ≤ (afterFirst b).val+3*tailSpan T+16 at ih
    cases b <;> simp [tailSpan,afterFirst,First.val] at * <;> omega
  case case7 =>
    rename_i a G b T d ih
    change a.val+13+d.1 ≤ a.val+3*tailSpan (true::b::T)+16
    change d.1 ≤ (afterFirst b).val+3*tailSpan T+16 at ih
    cases b <;> simp [tailSpan,afterFirst,First.val] at * <;> omega

def phaseClock : Phase → Nat
  | .a => 17
  | .b => 21
  | .f => 20

def scanCharge (s : ScanResult) : Nat :=
  s.cost + match s.stop with
  | .exit _ a T => a.val + 3*tailSpan T
  | .halt _ _ => 0

theorem scanCharge_bump (n : Nat) (s : ScanResult) :
    scanCharge (bump n s) = n + scanCharge s := by
  cases s
  simp [scanCharge,bump,Nat.add_assoc]

theorem scan_clock (v : Variant) (p : Phase) (G : List Nat) (T : List Bool) :
    scanCharge (scan v p G T) ≤ 5*span G + phaseClock p + 3*tailSpan T := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals try simp only [scanCharge_bump]
  all_goals first
    | (rename_i ih; simp [phaseClock,span,tailSpan] at * <;> omega)
    | (cases v <;> simp [scanCharge,phaseClock,span,tailSpan,First.val] <;> omega)
    | (simp [scanCharge,phaseClock,span,tailSpan,First.val] <;> omega)

def returnTime : ReturnResult → Nat
  | .live c _ => c
  | .halted c => c

theorem canonical_clock (v : Variant) (G : List Nat) :
    returnTime (canonical v G) ≤ 5*span G + 39 := by
  unfold canonical
  have hc := scan_clock v .a G [false]
  simp [phaseClock,tailSpan] at hc
  generalize hs : scan v .a G [false] = s at hc ⊢
  cases s with
  | mk k stop =>
    cases stop with
    | halt J T => simp [returnTime,scanCharge] at * <;> omega
    | exit J a T =>
      have hd := decode_clock a J T
      simp [returnTime,scanCharge] at * <;> omega

#print axioms canonical_clock
end BB6Coverage.Agent46Gap

namespace BB6Coverage.Agent46Gap

/-- Only the terminal two-gap pattern 11 can produce the exceptional
    span-neutral 1LB return. rareInput also handles the pending F phase. -/
def ends11 (G : List Nat) : Prop := ∃ P, G = P ++ [1,1]

def rareInput (p : Phase) (G : List Nat) : Prop :=
  ends11 G ∨ (p = .f ∧ G = [1])

theorem ends11_cons {g : Nat} {G : List Nat} (h : ends11 G) :
    ends11 (g::G) := by
  obtain ⟨P,hP⟩ := h
  exact ⟨g::P,by rw [hP]; rfl⟩

theorem rare_cons {p q : Phase} {g : Nat} {G : List Nat}
    (h : rareInput q G) (hf : q = .f → g = 1) :
    rareInput p (g::G) := by
  rcases h with h | ⟨hq,hG⟩
  · exact Or.inl (ends11_cons h)
  · have hg := hf hq
    subst g
    subst G
    exact Or.inl ⟨[],rfl⟩

def sharpExit (v : Variant) (b : Nat) (rare : Prop) (s : ScanEnd) : Prop :=
  match s with
  | .exit H a T =>
    b ≤ span H + a.val + tailSpan T + 2 ∨
      (v = .lb1 ∧ H = [] ∧ a = .two ∧ rare)
  | .halt _ _ => True

theorem sharp_transfer {v : Variant} {b c : Nat} {r t : Prop} {s : ScanEnd}
    (h : sharpExit v b r s) (he : b=c) (hr : r → t) :
    sharpExit v c t s := by
  subst c
  cases s with
  | halt => trivial
  | exit H a T =>
    rcases h with h | ⟨hv,hH,ha,hh⟩
    · exact Or.inl h
    · exact Or.inr ⟨hv,hH,ha,hr hh⟩

theorem scan_sharp (v : Variant) (p : Phase) (G : List Nat) (T : List Bool) :
    sharpExit v (budget p G T) (rareInput p G) (scan v p G T).stop := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals simp only [bump]
  all_goals first
    | (rename_i ih; refine sharp_transfer ih ?_ ?_;
       · simp [budget,phaseBase,span,tailSpan] <;> omega
       · intro hr; first
         | exact rare_cons hr (by decide)
         | exact rare_cons (q:=.a) (rare_cons hr (by decide)) (by decide))
    | (simp [sharpExit,budget,phaseBase,span,tailSpan,First.val,rareInput] <;> omega)
    | (cases v <;> simp [sharpExit,budget,phaseBase,span,tailSpan,First.val,rareInput] <;> omega)

#print axioms scan_sharp
end BB6Coverage.Agent46Gap

namespace BB6Coverage.Agent46Gap

def hasSuffix (G W : List Nat) : Prop := ∃ P, G = P ++ W

theorem hasSuffix_cons {g : Nat} {G W : List Nat} (h : hasSuffix G W) :
    hasSuffix (g::G) W := by
  obtain ⟨P,hP⟩ := h
  exact ⟨g::P,by rw [hP]; rfl⟩

theorem decode_suffix (a : First) (G : List Nat) (T : List Bool) (W : List Nat)
    (h : hasSuffix G W) : hasSuffix (decode a G T).2 W := by
  fun_induction decode a G T
  all_goals first
    | exact h
    | exact hasSuffix_cons h
    | exact hasSuffix_cons (hasSuffix_cons h)
    | (rename_i ih; exact ih (hasSuffix_cons h))
    | (rename_i ih; exact ih (hasSuffix_cons (hasSuffix_cons h)))

theorem suffix3_not11 {G : List Nat} (h : hasSuffix G [3]) : ¬ends11 G := by
  obtain ⟨P,hP⟩ := h
  rintro ⟨Q,hQ⟩
  have he := congrArg List.reverse (hP.symm.trans hQ)
  simp at he

theorem suffix21_not11 {G : List Nat} (h : hasSuffix G [2,1]) : ¬ends11 G := by
  obtain ⟨P,hP⟩ := h
  rintro ⟨Q,hQ⟩
  have he := congrArg List.reverse (hP.symm.trans hQ)
  simp at he

theorem decode_rare_not11 (T : List Bool) (ht : T ≠ []) :
    ¬ends11 (decode .two [] T).2 := by
  match T with
  | [] => contradiction
  | [false] => exact suffix3_not11 ⟨[],by simp [decode,First.val]⟩
  | [true] => exact suffix21_not11 ⟨[],by simp [decode,First.val]⟩
  | false::b::T =>
    simp only [decode,First.val]
    exact suffix3_not11 (decode_suffix _ _ _ _ ⟨[],rfl⟩)
  | true::b::T =>
    simp only [decode,First.val]
    exact suffix21_not11 (decode_suffix _ _ _ _ ⟨[],rfl⟩)

/-- The only possible span-neutral return is 1LB consuming terminal 11.
    Its output cannot end in 11, so it cannot be followed by another. -/
theorem canonical_growth_or_rare (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) :
    span G + 2 ≤ span H ∨ (v = .lb1 ∧ ends11 G ∧ ¬ends11 H) := by
  unfold canonical at h
  have hb := scan_sharp v .a G [false]
  have ht := scan_nonempty v .a G [false] (by simp)
  generalize he : scan v .a G [false] = s at hb ht h
  cases s with
  | mk k stop =>
    cases stop with
    | halt J T => simp at h
    | exit J a T =>
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨_,hH⟩
      simp only [nonemptyExit] at ht
      rcases hb with hb | ⟨hv,hJ,ha,hr⟩
      · left
        rw [← hH,decode_span]
        simp [budget,phaseBase,tailSpan] at hb
        simp [bonus,ht]
        omega
      · right
        subst J
        subst a
        rw [←hH]
        exact ⟨hv,hr.resolve_right (by simp),decode_rare_not11 T ht⟩

noncomputable def clockRank (G : List Nat) : Nat := by
  classical
  exact span G + if ends11 G then 0 else 1

theorem clockRank_bounds (G : List Nat) :
    span G ≤ clockRank G ∧ clockRank G ≤ span G+1 := by
  classical
  unfold clockRank
  split <;> omega

theorem canonical_rank (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : clockRank G + 1 ≤ clockRank H := by
  classical
  have hg := clockRank_bounds G
  have hh := clockRank_bounds H
  rcases canonical_growth_or_rare v G H n h with h' | ⟨_,hG,hH⟩
  · omega
  · have hs := canonical_span v G H n h
    simp [clockRank,hG,hH]
    omega

#print axioms canonical_rank
end BB6Coverage.Agent46Gap

namespace BB6Coverage.Agent46Gap

/-- A quadratic accounting potential, paying for every live return. -/
def clockPotential (r : Nat) : Nat := 3*r*r+36*r

theorem clockPotential_mono {r s : Nat} (h : r ≤ s) :
    clockPotential r ≤ clockPotential s := by
  unfold clockPotential
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) h) (Nat.mul_le_mul_left 36 h)

theorem clockPotential_step (r : Nat) :
    clockPotential r + (5*r+39) ≤ clockPotential (r+1) := by
  simp [clockPotential,Nat.mul_add,Nat.add_mul] <;> omega

theorem canonical_potential (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) :
    clockPotential (clockRank G) + n ≤ clockPotential (clockRank H) := by
  have hc := canonical_clock v G
  rw [h] at hc
  change n ≤ 5*span G+39 at hc
  have hb := (clockRank_bounds G).1
  have hr := canonical_rank v G H n h
  have hp := clockPotential_step (clockRank G)
  have hm := clockPotential_mono hr
  omega

/-- Both the number of returns and the actual primitive clock are
    controlled by the final canonical word, with no numerical cutoff. -/
theorem iterate_rank_clock (v : Variant) (k n : Nat) (G H : List Nat)
    (h : iterate v k G = .live n H) :
    clockRank G+k ≤ clockRank H ∧
    clockPotential (clockRank G)+n ≤ clockPotential (clockRank H) := by
  induction k generalizing n G H with
  | zero =>
    simp [iterate] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | succ k ih =>
    rw [iterate] at h
    cases he : canonical v G with
    | halted m => rw [he] at h; contradiction
    | live m J =>
      rw [he] at h
      change addReturn m (iterate v k J) = .live n H at h
      cases hj : iterate v k J with
      | halted t => rw [hj] at h; contradiction
      | live t K =>
        rw [hj] at h
        simp only [addReturn,ReturnResult.live.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hr := canonical_rank v G J m he
        have hp := canonical_potential v G J m he
        obtain ⟨hk,ht⟩ := ih t J K hj
        exact ⟨by omega,by omega⟩

theorem iterate_halt_split (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k G = .halted n) :
    ∃ j u H c, j<k ∧ iterate v j G = .live u H ∧
      canonical v H = .halted c ∧ n=u+c := by
  induction k generalizing n G with
  | zero => simp [iterate] at h
  | succ k ih =>
    rw [iterate] at h
    cases he : canonical v G with
    | halted m =>
      rw [he] at h
      have hm : m=n := ReturnResult.halted.inj h
      exact ⟨0,0,G,m,by omega,rfl,he,by omega⟩
    | live m J =>
      rw [he] at h
      change addReturn m (iterate v k J) = .halted n at h
      cases hj : iterate v k J with
      | live t H => rw [hj] at h; contradiction
      | halted t =>
        rw [hj] at h
        have ht : m+t=n := ReturnResult.halted.inj h
        obtain ⟨j,u,H,c,hj',hu,hc,ht'⟩ := ih t J hj
        refine ⟨j+1,m+u,H,c,by omega,?_,hc,by omega⟩
        simp [iterate,he,hu,addReturn]

theorem halted_clock_bound (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k G = .halted n) :
    ∃ j u H c, j<k ∧ iterate v j G = .live u H ∧
      canonical v H = .halted c ∧ n=u+c ∧
      clockPotential (clockRank G)+n ≤ clockPotential (span H+2) := by
  obtain ⟨j,u,H,c,hj,hu,hc,hn⟩ := iterate_halt_split v k n G h
  have hp := (iterate_rank_clock v j u G H hu).2
  have hq := canonical_clock v H
  rw [hc] at hq
  change c ≤ 5*span H+39 at hq
  have hr := clockRank_bounds H
  have hs := clockPotential_step (clockRank H)
  have hm := clockPotential_mono (r:=clockRank H+1) (s:=span H+2) (by omega)
  exact ⟨j,u,H,c,hj,hu,hc,hn,by omega⟩

theorem root_rank : clockRank [2,0,2] = 8 := by
  classical
  have h : ¬ends11 [2,0,2] := by
    rintro ⟨P,hP⟩
    have he := congrArg List.reverse hP
    simp at he
  simp [clockRank,span,h]

theorem root_clockPotential : clockPotential (clockRank [2,0,2]) = 480 := by
  rw [root_rank]
  decide

#print axioms iterate_rank_clock
#print axioms halted_clock_bound
#print axioms root_clockPotential
end BB6Coverage.Agent46Gap
