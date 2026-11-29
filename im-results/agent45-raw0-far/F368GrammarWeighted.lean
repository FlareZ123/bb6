import F368GrammarTotal
namespace F368
namespace Grammar
open NestedFatal (U V B C A X Y)
open ValuationHazard (AA)
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def tokenWeight : Tok → Nat
  | .u | .v => 0
  | .capB | .c => 1
  | .b => 2

def weight : List Tok → Nat
  | [] => 0
  | x::w => tokenWeight x + weight w

theorem weight_vs (n : Nat) (w : List Tok) :
    weight (List.replicate n Tok.v ++ w) = weight w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,weight,tokenWeight,ih]

theorem weight_addFour (w : List Tok) (h : bLead w = true) :
    weight (addFour w) ≤ weight w + 1 := by
  induction w with
  | nil => simp [bLead] at h
  | cons x w ih =>
    cases x with
    | u => simpa [addFour,weight,tokenWeight] using ih h
    | v => simp [addFour,weight,tokenWeight] <;> omega
    | capB => simp [addFour,weight,tokenWeight] <;> omega
    | c => simp [bLead] at h
    | b => simp [addFour,weight,tokenWeight] <;> omega

structure WeightedGood (p : Scan) (w g : List Tok) : Prop where
  growth : inputSize p w < gSize g
  anomalies : anom g ≤ anom w + allowance p
  leading : Lead p w g
  weighted : weight g ≤ weight w + allowance p

def WeightedCert (p : Scan) (w : List Tok) : Prop :=
  (∃ t, ∀ r, run t (entry p w r) = none) ∨
  (∃ g t, WeightedGood p w g ∧ ∀ r, run t (entry p w r) = some (a (gTape g) r))

theorem liftWeighted {p q : Scan} {w u : List Tok} {n m : Nat}
    (child : WeightedCert q u) (R : Tape → Tape) (out : List Tok → List Tok)
    (front : ∀ r, run n (entry p w r) = some (entry q u (R r)))
    (back : ∀ g r, run m (a (gTape g) (R r)) = some (a (gTape (out g)) r))
    (inv : ∀ g, WeightedGood q u g → WeightedGood p w (out g)) : WeightedCert p w := by
  rcases child with ⟨t,ht⟩ | ⟨g,t,hg,ht⟩
  · exact Or.inl ⟨n+t,fun r => by rw [run_add,front r]; exact ht (R r)⟩
  · exact Or.inr ⟨out g,n+t+m,inv g hg,fun r =>
      run_comp (run_comp (front r) (ht (R r))) (back g r)⟩


/-- A single recursive expansion, with all children supplied at strictly
    smaller lexicographic rank. The anomaly/leading bounds are part of
    the certificate used to justify the second child of nested calls. -/
theorem weightedAux (p : Scan) (w : List Tok)
    (smaller : ∀ q u, Smaller q u p w → WeightedCert q u) : WeightedCert p w := by
  cases p with
  | D =>
    cases w with
    | nil =>
      refine Or.inr ⟨[.v],23,⟨?_,?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
      · intro r; exact dZ r
    | cons x w =>
      cases x with
      | u =>
        refine liftWeighted (smaller .D w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre Y r) (fun g => .v::g) (n:=8) (m:=6) ?_ ?_ ?_
        · intro r; exact dU (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | v =>
        refine liftWeighted (smaller .P w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (id) (id) (n:=0) (m:=0) ?_ ?_ ?_
        · intro r; exact rfl
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact fun _ => hl.2
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | capB =>
        refine liftWeighted (smaller .E w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (fun r => pre Y r) (fun g => .v::g) (n:=10) (m:=6) ?_ ?_ ?_
        · intro r; exact dB (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | c =>
        refine Or.inr ⟨.u::w,19,⟨?_,?_,?_,?_⟩,?_⟩
        · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
        · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
        · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
        · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
        · intro r; exact dC (gTape w) r
      | b =>
        refine Or.inr ⟨.c::w,7,⟨?_,?_,?_,?_⟩,?_⟩
        · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
        · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
        · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
        · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
        · intro r; exact db (gTape w) r
  | E =>
    cases w with
    | nil =>
      refine Or.inr ⟨[.v],21,⟨?_,?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
      · intro r; exact eZ r
    | cons x w =>
      cases x with
      | u =>
        refine liftWeighted (smaller .E w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre Y r) (fun g => .v::g) (n:=8) (m:=6) ?_ ?_ ?_
        · intro r; exact eU (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | v =>
        refine liftWeighted (smaller .E w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre Y r) (fun g => .v::g) (n:=10) (m:=6) ?_ ?_ ?_
        · intro r; exact eV (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | capB =>
        refine Or.inr ⟨.v::.c::w,21,⟨?_,?_,?_,?_⟩,?_⟩
        · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
        · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
        · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
        · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
        · intro r; exact eB (gTape w) r
      | c =>
        refine liftWeighted (smaller (.M 0) w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (id) (id) (n:=8) (m:=0) ?_ ?_ ?_
        · intro r; exact eC (gTape w) r
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact vLead_uv hl
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | b =>
        refine liftWeighted (smaller .P w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (id) (id) (n:=0) (m:=0) ?_ ?_ ?_
        · intro r; exact rfl
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact uLead_uv hl.1
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
  | P =>
    cases w with
    | nil =>
      refine Or.inr ⟨[.u,.capB],79,⟨?_,?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
      · intro r; exact pZ r
    | cons x w =>
      cases x with
      | u =>
        refine liftWeighted (smaller .P w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre rawU r) (fun g => .u::g) (n:=36) (m:=6) ?_ ?_ ?_
        · intro r; exact pU (gTape w) r
        · intro g r; exact restoreU (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact ⟨rfl,hl.2⟩
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | v =>
        refine liftWeighted (smaller .D w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre rawUV r) (fun g => .u::.v::g) (n:=44) (m:=12) ?_ ?_ ?_
        · intro r; exact pV (gTape w) r
        · intro g r; exact restoreUV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | capB =>
        refine liftWeighted (smaller .D w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (fun r => pre rawUB r) (fun g => .u::.capB::g) (n:=56) (m:=14) ?_ ?_ ?_
        · intro r; exact pB (gTape w) r
        · intro g r; exact restoreUB (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | c =>
        rcases smaller .E w (smaller_anom (by simp [anom,tokenAnom] <;> omega)) with ⟨t,ht⟩ | ⟨h,t,hgood,ht⟩
        · refine Or.inl ⟨39+t,?_⟩
          intro r
          rw [run_add]; change (run 39 (d (pre V (pre C (gTape w))) r)).bind (run t) = none
          rw [pC (gTape w) r]
          exact ht (pre oddCarry r)
        · have ha : anom h < anom (.c::w) := by
            have hh := hgood.anomalies
            simp [allowance,anom,tokenAnom] at hh ⊢
            omega
          rcases smaller .D h (smaller_anom ha) with ⟨s,hs⟩ | ⟨g,s,hgg,hs⟩
          · refine Or.inl ⟨39+t+2+s,?_⟩
            intro r
            have h0 := run_comp (run_comp (pC (gTape w) r) (ht (pre oddCarry r))) (carryOddExit (gTape h) r)
            rw [run_add]; simp only [entry,gTape,bits] at h0 ⊢; rw [h0]
            exact hs (pre rawA4 r)
          · have hb : bLead g = true := hgg.leading hgood.leading
            obtain ⟨hTape,hSize,hAnom,hU,hB⟩ := addFour_props g hb
            refine Or.inr ⟨addFour g,39+t+2+s+8,⟨?_,?_,⟨hU,hB⟩,?_⟩,?_⟩
            · have h1 := hgood.growth
              have h2 := hgg.growth
              simp [inputSize,gSize,tokenSize] at h1 h2 ⊢
              omega
            · have h1 := hgood.anomalies
              have h2 := hgg.anomalies
              simp [allowance,anom,tokenAnom] at h1 h2 ⊢
              omega
            · have h1 := hgood.weighted
              have h2 := hgg.weighted
              have h3 := weight_addFour g hb
              simp [weight,tokenWeight,allowance,weight_vs] at h1 h2 ⊢
              omega
            · intro r
              rw [hTape]
              exact run_comp (run_comp (run_comp (run_comp (pC (gTape w) r) (ht (pre oddCarry r))) (carryOddExit (gTape h) r)) (hs (pre rawA4 r))) (restoreA4 (gTape g) r)
      | b =>
        refine liftWeighted (smaller .D w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (fun r => pre rawUb r) (fun g => .u::.b::g) (n:=32) (m:=10) ?_ ?_ ?_
        · intro r; exact pb (gTape w) r
        · intro g r; exact restoreUb (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
  | M k =>
    cases w with
    | nil =>
      refine Or.inr ⟨List.replicate (k+2) Tok.v ++ [.c],73+22*k,⟨?_,?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · exact lead_vs (k+1) [.c]
      · simp [weight,tokenWeight,allowance,weight_vs] <;> omega
      · intro r; rw [tape_vs]; exact mZ k r
    | cons x w =>
      cases x with
      | u =>
        refine liftWeighted (smaller (.M (k+1)) w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (id) (id) (n:=8) (m:=0) ?_ ?_ ?_
        · intro r; exact by rw [entry,entry,NestedFatal.pre_repeat_succ]; exact NestedFatal.markedU (gTape w) (pre (repeats X k) (pre Y r))
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact hl
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | v =>
        refine liftWeighted (smaller (.M 0) w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre (repeats Y (k+1)) r) (fun g => List.replicate (k+1) Tok.v ++ g) (n:=24+16*k) (m:=6*(k+1)) ?_ ?_ ?_
        · intro r; exact by
            rw [show 24+16*k = 14+6*k+2+10*k+8 by omega]
            change run _ (d (cons true (pre V (gTape w))) (pre (repeats X k) (pre Y r))) =
              some (d (cons true (gTape w)) (pre Y (pre (repeats Y (k+1)) r)))
            rw [← NestedFatal.pre_repeat_succ_right Y k r]
            exact NestedFatal.markedV_flush k (gTape w) r
        · intro g r; exact by rw [tape_vs]; exact restoreVs (k+1) (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl,hw⟩
          refine ⟨?_,?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact lead_vs k g
          · simp [weight,tokenWeight,allowance,weight_vs] at hw ⊢ <;> omega
      | capB =>
        rcases smaller .P w (smaller_anom (by simp [anom,tokenAnom] <;> omega)) with ⟨t,ht⟩ | ⟨h,t,hgood,ht⟩
        · refine Or.inl ⟨5+t,?_⟩
          intro r
          rw [run_add]; change (run 5 (d (cons true (pre B (gTape w))) (pre (repeats X k) (pre Y r)))).bind (run t) = none
          rw [mB (gTape w) (pre (repeats X k) (pre Y r))]
          exact ht (pre [false,true,true] (pre (repeats X k) (pre Y r)))
        · have ha : anom h ≤ anom (.capB::w) := by
            have hh := hgood.anomalies
            simp [allowance,anom,tokenAnom] at hh ⊢
            omega
          rcases smaller .E h (smaller_flag ha (by simp [markFlag])) with ⟨s,hs⟩ | ⟨g,s,hgg,hs⟩
          · refine Or.inl ⟨5+t+(4+16*k)+s,?_⟩
            intro r
            have h0 := run_comp (run_comp (mB (gTape w) (pre (repeats X k) (pre Y r))) (ht (pre [false,true,true] (pre (repeats X k) (pre Y r))))) (markedOddExit k (gTape h) r)
            rw [run_add]; simp only [entry,gTape,bits] at h0 ⊢; rw [h0]
            exact hs (pre (repeats Y (k+1)) r)
          · refine Or.inr ⟨List.replicate (k+1) Tok.v ++ g,5+t+(4+16*k)+s+6*(k+1),⟨?_,?_,lead_vs k g,?_⟩,?_⟩
            · have h1 := hgood.growth
              have h2 := hgg.growth
              simp [inputSize,gSize,tokenSize,size_vs] at h1 h2 ⊢
              omega
            · have h1 := hgood.anomalies
              have h2 := hgg.anomalies
              simp [allowance,anom,tokenAnom,anom_vs] at h1 h2 ⊢
              omega
            · have h1 := hgood.weighted
              have h2 := hgg.weighted
              simp [weight,tokenWeight,allowance,weight_vs] at h1 h2 ⊢
              omega
            · intro r
              rw [tape_vs]
              exact run_comp (run_comp (run_comp (run_comp (mB (gTape w) (pre (repeats X k) (pre Y r))) (ht (pre [false,true,true] (pre (repeats X k) (pre Y r))))) (markedOddExit k (gTape h) r)) (hs (pre (repeats Y (k+1)) r))) (restoreVs (k+1) (gTape g) r)
      | c =>
        exact Or.inl ⟨9,fun r => NestedFatal.markedC_fatal (gTape w) (pre (repeats X k) (pre Y r))⟩
      | b =>
        rcases smaller .E w (smaller_anom (by simp [anom,tokenAnom] <;> omega)) with ⟨t,ht⟩ | ⟨h,t,hgood,ht⟩
        · refine Or.inl ⟨7+t,?_⟩
          intro r
          rw [run_add]; change (run 7 (d (cons true (pre bBits (gTape w))) (pre (repeats X k) (pre Y r)))).bind (run t) = none
          rw [mb (gTape w) (pre (repeats X k) (pre Y r))]
          exact ht (pre [false,true,true] (pre (repeats X k) (pre Y r)))
        · have ha : anom h ≤ anom (.b::w) := by
            have hh := hgood.anomalies
            simp [allowance,anom,tokenAnom] at hh ⊢
            omega
          rcases smaller .E h (smaller_flag ha (by simp [markFlag])) with ⟨s,hs⟩ | ⟨g,s,hgg,hs⟩
          · refine Or.inl ⟨7+t+(4+16*k)+s,?_⟩
            intro r
            have h0 := run_comp (run_comp (mb (gTape w) (pre (repeats X k) (pre Y r))) (ht (pre [false,true,true] (pre (repeats X k) (pre Y r))))) (markedOddExit k (gTape h) r)
            rw [run_add]; simp only [entry,gTape,bits] at h0 ⊢; rw [h0]
            exact hs (pre (repeats Y (k+1)) r)
          · refine Or.inr ⟨List.replicate (k+1) Tok.v ++ g,7+t+(4+16*k)+s+6*(k+1),⟨?_,?_,lead_vs k g,?_⟩,?_⟩
            · have h1 := hgood.growth
              have h2 := hgg.growth
              simp [inputSize,gSize,tokenSize,size_vs] at h1 h2 ⊢
              omega
            · have h1 := hgood.anomalies
              have h2 := hgg.anomalies
              simp [allowance,anom,tokenAnom,anom_vs] at h1 h2 ⊢
              omega
            · have h1 := hgood.weighted
              have h2 := hgg.weighted
              simp [weight,tokenWeight,allowance,weight_vs] at h1 h2 ⊢
              omega
            · intro r
              rw [tape_vs]
              exact run_comp (run_comp (run_comp (run_comp (mb (gTape w) (pre (repeats X k) (pre Y r))) (ht (pre [false,true,true] (pre (repeats X k) (pre Y r))))) (markedOddExit k (gTape h) r)) (hs (pre (repeats Y (k+1)) r))) (restoreVs (k+1) (gTape g) r)

/-- Totality of all grammar calls, including both nested continuations,
    with strict physical growth and the anomaly bound for every return. -/
theorem weightedCertify (p : Scan) (w : List Tok) : WeightedCert p w :=
  weightedAux p w (fun q u h => weightedCertify q u)
termination_by rank p w
decreasing_by
  exact h



/-- Uniform strict decrease of nonempty normalized clean suffixes.
    The output need not have a regular-prefix normal form; stripping
    a U/V prefix preserves its weight. -/
theorem clean_decreases (x : Tok) (w : List Tok)
    (h : x = .capB ∨ x = .c ∨ x = .b) :
    (∃ t, ∀ r, run t (entry .D (x::w) r) = none) ∨
    (∃ g t, weight g + 1 ≤ weight (x::w) ∧
      ∀ r, run t (entry .D (x::w) r) = some (a (gTape g) r)) := by
  rcases h with rfl | rfl | rfl
  · rcases weightedCertify .E w with ⟨t,ht⟩ | ⟨g,t,hg,ht⟩
    · refine Or.inl ⟨10+t,?_⟩
      intro r
      change run (10+t) (d (pre B (gTape w)) r) = none
      rw [run_add,dB]
      exact ht (pre Y r)
    · refine Or.inr ⟨.v::g,10+t+6,?_,?_⟩
      · have hw := hg.weighted
        simp [allowance,weight,tokenWeight] at hw ⊢
        omega
      · intro r
        exact run_comp (run_comp (dB (gTape w) r) (ht (pre Y r))) (restoreV (gTape g) r)
  · refine Or.inr ⟨.u::w,19,?_,fun r => dC (gTape w) r⟩
    simp [weight,tokenWeight] <;> omega
  · refine Or.inr ⟨.c::w,7,?_,fun r => db (gTape w) r⟩
    simp [weight,tokenWeight] <;> omega

#print axioms weightedCertify
#print axioms clean_decreases
end Grammar
end F368
