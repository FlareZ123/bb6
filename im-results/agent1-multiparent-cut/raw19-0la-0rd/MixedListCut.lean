import PackedCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1MixedListCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit
open BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle

/-- A proof-carrying canonical partition with finite-stack certificates inline.
    The search program does not participate in any of these proofs. -/
inductive Tree where
  | unresolved
  | closed (a : Audit)
  | state (mask : Nat)
  | automata (c : BB6.Agent32FastBiDFA.Cert)
  | bounded (xs : List Nat) (B : Nat) (safe : ∀ m, compatible (FAR.fromCodes xs) m → WeightedBound B m)
  | split (n : Nat) (s : Slot) (kids : List (Move × Tree))

def canonicalMoves (cut : Nat) : List Move :=
  moves.filter (fun mv => decide (mv.next.val ≤ cut))

def checkAt (B : Nat) : Nat → List Nat → Nat → Nat → H → Tree → Bool
  | _, _, _, _, _, .unresolved => false
  | _, xs, _, t, z, .closed a => closedAt B (FAR.fromCodes xs) t z a
  | _, xs, _, _, _, .state mask => BB6.Agent46StateClosure.stateCheck (FAR.fromCodes xs) mask
  | _, xs, _, _, _, .automata c => BB6.Agent32FastBiDFA.check (FAR.fromCodes xs) c
  | _, xs, _, _, _, .bounded ys C _ => (xs == ys) && decide (C ≤ B)
  | 0, _, _, _, _, .split _ _ _ => false
  | fuel+1, xs, cut, t, z, .split n s kids =>
    decide (kids.map Prod.fst = canonicalMoves cut) &&
      match advanceH (FAR.fromCodes xs) t z n with
      | none => false
      | some c => queryAt B (FAR.fromCodes xs) n s c &&
          kids.all (fun (mv,k) => checkAt B fuel (xs.set (slotIndex s) (moveCode mv)) (nextCut cut mv) n c k)

theorem nohalt_codes (xs : List Nat) : weightedTNFNoAssignedHalt (FAR.fromCodes xs) := by
  intro s
  rcases s with ⟨q,a⟩
  unfold FAR.fromCodes
  split
  · split <;> simp

def supportOK (p : PartialMachine) (cut : Nat) : Bool :=
  (List.finRange 6).all (fun q => [false,true].all (fun b =>
    match p (q,b) with
    | none => true
    | some none => decide (q.val < cut)
    | some (some mv) => decide (q.val < cut ∧ mv.next.val < cut)))

theorem supportOK_sound {p cut} (h : supportOK p cut = true) : TNFSupport p cut := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hb : b ∈ [false,true] := by cases b <;> simp
  have ha := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) b hb
  rw [ht] at ha
  cases t with
  | none =>
    refine ⟨of_decide_eq_true ha,?_⟩
    intro mv hmv; contradiction
  | some mv =>
    have hc : q.val < cut ∧ mv.next.val < cut := of_decide_eq_true ha
    refine ⟨hc.1,?_⟩
    intro v hv; cases hv; exact hc.2

theorem sound (B fuel : Nat) (xs : List Nat) (cut t : Nat) (z : H) (a : Tree)
    (hlen : xs.length = 12) (hcut : 0 < cut) (hs : TNFSupport (FAR.fromCodes xs) cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (hp : runH (FAR.fromCodes xs) t startH = some z)
    (h : checkAt B fuel xs cut t z a = true) :
    ∀ m, compatible (FAR.fromCodes xs) m → WeightedBound B m := by
  induction fuel generalizing a xs cut t z with
  | zero =>
    cases a with
    | unresolved => simp [checkAt] at h
    | closed a => exact (certifiedZip B (FAR.fromCodes xs) a hf (nohalt_codes xs) (closedAt_sound hp h)).sound
    | state mask =>
      intro m hm
      exact weighted_never B m (BB6.Agent46StateClosure.stateCheck_sound _ mask h m hm)
    | automata c =>
      intro m hm
      exact weighted_never B m (BB6.Agent32FastBiDFA.never _ c h m hm)
    | bounded ys C safe =>
      have he : xs = ys ∧ C ≤ B := by simpa only [checkAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using h
      obtain ⟨heq,hbound⟩ := he
      subst ys
      intro m hm k d hk hd
      exact Nat.le_trans (safe m hm k d hk hd) hbound
    | split n s kids => simp [checkAt] at h
  | succ fuel ih =>
    cases a with
    | unresolved => simp [checkAt] at h
    | closed a => exact (certifiedZip B (FAR.fromCodes xs) a hf (nohalt_codes xs) (closedAt_sound hp h)).sound
    | state mask =>
      intro m hm
      exact weighted_never B m (BB6.Agent46StateClosure.stateCheck_sound _ mask h m hm)
    | automata c =>
      intro m hm
      exact weighted_never B m (BB6.Agent32FastBiDFA.never _ c h m hm)
    | bounded ys C safe =>
      have he : xs = ys ∧ C ≤ B := by simpa only [checkAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using h
      obtain ⟨heq,hbound⟩ := he
      subst ys
      intro m hm k d hk hd
      exact Nat.le_trans (safe m hm k d hk hd) hbound
    | split n s kids =>
      simp only [checkAt,advanceH_eq _ _ _ hp,Bool.and_eq_true,decide_eq_true_eq] at h
      cases hr : runH (FAR.fromCodes xs) n startH with
      | none => simp [hr] at h
      | some c =>
        simp only [hr,Bool.and_eq_true] at h
        obtain ⟨hkeys,hquery,hkids⟩ := h
        have hu := queryAt_hole hquery
        have hq := queryFast_sound ((queryAt_eq B _ n s c hr).symm ▸ hquery)
        obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hq
        cases hk : knownRun (FAR.fromCodes xs) n with
        | none => simp [hk] at hread
        | some d =>
          have hslot : readSlot d = s := by simpa [hk] using hread
          have hsl : s.1.val < cut := by
            rw [← hslot]
            exact knownRun_support _ _ hcut hs n d hk
          have hhalt : ∀ m, compatible (refine (FAR.fromCodes xs) s none) m → WeightedBound B m := by
            rw [← hslot]
            exact first_hole_weighted_halt B _ n d hf hk
              (by simpa only [hslot] using hhole)
              (by simpa only [hslot] using weightOK_sound _ s n B hw)
          have hchild : ∀ mv : Move, mv.next.val ≤ cut →
              ∀ m, compatible (refine (FAR.fromCodes xs) s (some mv)) m → WeightedBound B m := by
            intro mv hv
            have hmem : mv ∈ kids.map Prod.fst := by
              rw [hkeys]
              exact List.mem_filter.mpr ⟨moves_complete mv, by simpa using hv⟩
            obtain ⟨⟨mv',k⟩,hmem,heq⟩ := List.mem_map.mp hmem
            dsimp at heq
            subst mv'
            have hh := List.all_eq_true.mp hkids (mv,k) hmem
            have he := fromCodes_refine xs hlen s mv
            have hn : cut ≤ nextCut cut mv := Nat.le_max_left _ _
            have hpos : 0 < nextCut cut mv := Nat.lt_of_lt_of_le hcut hn
            have hnext : mv.next.val < nextCut cut mv := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
            have hs' := refine_support _ s mv cut (nextCut cut mv) hs hn (Nat.lt_of_lt_of_le hsl hn) hnext
            have hf' := refine_preserves_firstOne _ s (some mv) hu hf
            have hr' := refineRunH _ s mv hu n startH c hr
            rw [← he] at hs' hf' hr'
            rw [← he]
            exact ih _ _ _ _ k (by simpa only [List.length_set] using hlen) hpos hs' hf' hr' hh
          apply tnf_branch_sound B cut _ s hcut hs hu hsl hf hhalt
          · intro mv hv; exact hchild mv (Nat.le_of_lt hv)
          · intro q hq w r; exact hchild ⟨w,r,q⟩ (by simp only [hq, Nat.le_refl])

theorem cover (B fuel : Nat) (xs : List Nat) (cut t : Nat) (z : H) (a : Tree)
    (hlen : xs.length = 12) (hcut : 0 < cut) (hs : supportOK (FAR.fromCodes xs) cut = true)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (hp : runH (FAR.fromCodes xs) t startH = some z)
    (h : checkAt B fuel xs cut t z a = true) :
    ∀ m, compatible (FAR.fromCodes xs) m → WeightedBound B m :=
  sound B fuel xs cut t z a hlen hcut (supportOK_sound hs) hf hp h

#print axioms sound
#print axioms cover
end BB6.Agent1MixedListCut
