import F368GrammarLocal
namespace F368
namespace Grammar

open NestedFatal (U V B C A X Y)
open ValuationHazard (AA)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

inductive Tok where
  | u | v | capB | c | b
  deriving DecidableEq, Repr

def bits : Tok → List Bool
  | .u => U
  | .v => V
  | .capB => B
  | .c => C
  | .b => bBits

def tokenSize : Tok → Nat
  | .u | .v => 6
  | .capB => 8
  | .c => 5
  | .b => 4

def tokenAnom : Tok → Nat
  | .u | .v => 0
  | .capB | .c | .b => 1

def gTape : List Tok → Tape
  | [] => AA
  | x::w => pre (bits x) (gTape w)

def gSize : List Tok → Nat
  | [] => 4
  | x::w => tokenSize x + gSize w

def anom : List Tok → Nat
  | [] => 0
  | x::w => tokenAnom x + anom w

def bLead : List Tok → Bool
  | .u::w => bLead w
  | .v::_ | .capB::_ | .b::_ => true
  | _ => false

def uvLead : List Tok → Bool
  | .u::_ | .v::_ => true
  | _ => false

def uLead : List Tok → Bool
  | .u::_ => true
  | _ => false

def vLead : List Tok → Bool
  | .v::_ => true
  | _ => false

theorem uLead_uv {w : List Tok} (h : uLead w = true) : uvLead w = true := by
  cases w with
  | nil => simp [uLead] at h
  | cons x w => cases x <;> simp_all [uLead,uvLead]

theorem vLead_uv {w : List Tok} (h : vLead w = true) : uvLead w = true := by
  cases w with
  | nil => simp [vLead] at h
  | cons x w => cases x <;> simp_all [vLead,uvLead]

def addFour : List Tok → List Tok
  | .u::w => .u::addFour w
  | .v::w => .u::.capB::w
  | .capB::w => .u::.u::.b::w
  | .b::w => .u::.v::w
  | _ => []

theorem addFour_props (w : List Tok) (h : bLead w = true) :
    gTape (addFour w) = pre rawA4 (gTape w) ∧
    gSize (addFour w) = gSize w + 8 ∧
    anom (addFour w) ≤ anom w + 1 ∧
    uLead (addFour w) = true ∧ bLead (addFour w) = true := by
  induction w with
  | nil => simp [bLead] at h
  | cons x w ih =>
    cases x with
    | u =>
      obtain ⟨ht,hs,ha,hu,hb⟩ := ih h
      refine ⟨?_,?_,?_,rfl,hb⟩
      · change pre U (gTape (addFour w)) = pre rawA4 (pre U (gTape w))
        rw [ht]
        rfl
      · simp [addFour,gSize,tokenSize,hs] <;> omega
      · simpa [addFour,anom,tokenAnom] using ha
    | v => refine ⟨rfl,?_,?_,rfl,rfl⟩ <;> simp [addFour,gSize,tokenSize,anom,tokenAnom] <;> omega
    | capB => refine ⟨rfl,?_,?_,rfl,rfl⟩ <;> simp [addFour,gSize,tokenSize,anom,tokenAnom] <;> omega
    | c => simp [bLead] at h
    | b => refine ⟨rfl,?_,?_,rfl,rfl⟩ <;> simp [addFour,gSize,tokenSize,anom,tokenAnom] <;> omega

theorem tape_vs (n : Nat) (w : List Tok) :
    gTape (List.replicate n Tok.v ++ w) = pre (repeats V n) (gTape w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change pre V (gTape (List.replicate n Tok.v ++ w)) = _
    rw [ih,NestedFatal.pre_repeat_succ]

theorem size_vs (n : Nat) (w : List Tok) :
    gSize (List.replicate n Tok.v ++ w) = 6*n + gSize w := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,gSize,tokenSize,ih] <;> omega

theorem anom_vs (n : Nat) (w : List Tok) :
    anom (List.replicate n Tok.v ++ w) = anom w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,anom,tokenAnom,ih]

theorem lead_vs (n : Nat) (w : List Tok) :
    vLead (List.replicate (n+1) Tok.v ++ w) = true := rfl

inductive Scan where
  | D | E | P | M (k : Nat)

def entry (p : Scan) (w : List Tok) (r : Tape) : Config :=
  match p with
  | .D => d (gTape w) r
  | .E => d (pre A (gTape w)) r
  | .P => d (pre V (gTape w)) r
  | .M k => d (cons true (gTape w)) (pre (repeats X k) (pre Y r))

def inputSize (p : Scan) (w : List Tok) : Nat :=
  gSize w + match p with
  | .D => 0
  | .E => 2
  | .P => 6
  | .M k => 1+6*(k+1)

def allowance : Scan → Nat
  | .E => 0
  | _ => 1

def Lead (p : Scan) (w g : List Tok) : Prop :=
  match p with
  | .D => uvLead w = true → bLead g = true
  | .E => uvLead g = true
  | .P => uLead g = true ∧ bLead g = true
  | .M _ => vLead g = true

structure Good (p : Scan) (w g : List Tok) : Prop where
  growth : inputSize p w < gSize g
  anomalies : anom g ≤ anom w + allowance p
  leading : Lead p w g

def Cert (p : Scan) (w : List Tok) : Prop :=
  (∃ t, ∀ r, run t (entry p w r) = none) ∨
  (∃ g t, Good p w g ∧ ∀ r, run t (entry p w r) = some (a (gTape g) r))

theorem lift1 {p q : Scan} {w u : List Tok} {n m : Nat}
    (child : Cert q u) (R : Tape → Tape) (out : List Tok → List Tok)
    (front : ∀ r, run n (entry p w r) = some (entry q u (R r)))
    (back : ∀ g r, run m (a (gTape g) (R r)) = some (a (gTape (out g)) r))
    (inv : ∀ g, Good q u g → Good p w (out g)) : Cert p w := by
  rcases child with ⟨t,ht⟩ | ⟨g,t,hg,ht⟩
  · exact Or.inl ⟨n+t,fun r => by rw [run_add,front r]; exact ht (R r)⟩
  · exact Or.inr ⟨out g,n+t+m,inv g hg,fun r =>
      run_comp (run_comp (front r) (ht (R r))) (back g r)⟩

def markFlag : Scan → Nat
  | .M _ => 1
  | _ => 0

def rank (p : Scan) (w : List Tok) : Nat × Nat × Nat :=
  (anom w,markFlag p,w.length)

def Smaller (q : Scan) (u : List Tok) (p : Scan) (w : List Tok) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (rank q u) (rank p w)

theorem smaller_anom {p q : Scan} {w u : List Tok} (h : anom u < anom w) :
    Smaller q u p w := by
  unfold Smaller rank
  apply Prod.Lex.left
  exact h

theorem smaller_len {p q : Scan} {w u : List Tok}
    (ha : anom u = anom w) (hp : markFlag q = markFlag p)
    (hl : u.length < w.length) : Smaller q u p w := by
  unfold Smaller rank
  rw [ha,hp]
  apply Prod.Lex.right
  apply Prod.Lex.right
  exact hl

theorem smaller_flag {p q : Scan} {w u : List Tok}
    (ha : anom u ≤ anom w) (hp : markFlag q < markFlag p) : Smaller q u p w := by
  by_cases he : anom u = anom w
  · unfold Smaller rank
    rw [he]
    apply Prod.Lex.right
    apply Prod.Lex.left
    exact hp
  · apply smaller_anom
    omega

/-- A single recursive expansion, with all children supplied at strictly
    smaller lexicographic rank. The anomaly/leading bounds are part of
    the certificate used to justify the second child of nested calls. -/
theorem certifyAux (p : Scan) (w : List Tok)
    (smaller : ∀ q u, Smaller q u p w → Cert q u) : Cert p w := by
  cases p with
  | D =>
    cases w with
    | nil =>
      refine Or.inr ⟨[.v],23,⟨?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      · intro r; exact dZ r
    | cons x w =>
      cases x with
      | u =>
        refine lift1 (smaller .D w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre Y r) (fun g => .v::g) (n:=8) (m:=6) ?_ ?_ ?_
        · intro r; exact dU (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      | v =>
        refine lift1 (smaller .P w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (id) (id) (n:=0) (m:=0) ?_ ?_ ?_
        · intro r; exact rfl
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact fun _ => hl.2
      | capB =>
        refine lift1 (smaller .E w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (fun r => pre Y r) (fun g => .v::g) (n:=10) (m:=6) ?_ ?_ ?_
        · intro r; exact dB (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      | c =>
        refine Or.inr ⟨.u::w,19,⟨?_,?_,?_⟩,?_⟩
        · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
        · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
        · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
        · intro r; exact dC (gTape w) r
      | b =>
        refine Or.inr ⟨.c::w,7,⟨?_,?_,?_⟩,?_⟩
        · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
        · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
        · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
        · intro r; exact db (gTape w) r
  | E =>
    cases w with
    | nil =>
      refine Or.inr ⟨[.v],21,⟨?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      · intro r; exact eZ r
    | cons x w =>
      cases x with
      | u =>
        refine lift1 (smaller .E w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre Y r) (fun g => .v::g) (n:=8) (m:=6) ?_ ?_ ?_
        · intro r; exact eU (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      | v =>
        refine lift1 (smaller .E w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre Y r) (fun g => .v::g) (n:=10) (m:=6) ?_ ?_ ?_
        · intro r; exact eV (gTape w) r
        · intro g r; exact restoreV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      | capB =>
        refine Or.inr ⟨.v::.c::w,21,⟨?_,?_,?_⟩,?_⟩
        · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
        · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
        · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
        · intro r; exact eB (gTape w) r
      | c =>
        refine lift1 (smaller (.M 0) w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (id) (id) (n:=8) (m:=0) ?_ ?_ ?_
        · intro r; exact eC (gTape w) r
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact vLead_uv hl
      | b =>
        refine lift1 (smaller .P w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (id) (id) (n:=0) (m:=0) ?_ ?_ ?_
        · intro r; exact rfl
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact uLead_uv hl.1
  | P =>
    cases w with
    | nil =>
      refine Or.inr ⟨[.u,.capB],79,⟨?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      · intro r; exact pZ r
    | cons x w =>
      cases x with
      | u =>
        refine lift1 (smaller .P w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre rawU r) (fun g => .u::g) (n:=36) (m:=6) ?_ ?_ ?_
        · intro r; exact pU (gTape w) r
        · intro g r; exact restoreU (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact ⟨rfl,hl.2⟩
      | v =>
        refine lift1 (smaller .D w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre rawUV r) (fun g => .u::.v::g) (n:=44) (m:=12) ?_ ?_ ?_
        · intro r; exact pV (gTape w) r
        · intro g r; exact restoreUV (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
      | capB =>
        refine lift1 (smaller .D w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (fun r => pre rawUB r) (fun g => .u::.capB::g) (n:=56) (m:=14) ?_ ?_ ?_
        · intro r; exact pB (gTape w) r
        · intro g r; exact restoreUB (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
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
            refine Or.inr ⟨addFour g,39+t+2+s+8,⟨?_,?_,⟨hU,hB⟩⟩,?_⟩
            · have h1 := hgood.growth
              have h2 := hgg.growth
              simp [inputSize,gSize,tokenSize] at h1 h2 ⊢
              omega
            · have h1 := hgood.anomalies
              have h2 := hgg.anomalies
              simp [allowance,anom,tokenAnom] at h1 h2 ⊢
              omega
            · intro r
              rw [hTape]
              exact run_comp (run_comp (run_comp (run_comp (pC (gTape w) r) (ht (pre oddCarry r))) (carryOddExit (gTape h) r)) (hs (pre rawA4 r))) (restoreA4 (gTape g) r)
      | b =>
        refine lift1 (smaller .D w (smaller_anom (by simp [anom,tokenAnom] <;> omega))) (fun r => pre rawUb r) (fun g => .u::.b::g) (n:=32) (m:=10) ?_ ?_ ?_
        · intro r; exact pb (gTape w) r
        · intro g r; exact restoreUb (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · simp [Lead,uvLead,bLead,uLead,vLead,lead_vs]
  | M k =>
    cases w with
    | nil =>
      refine Or.inr ⟨List.replicate (k+2) Tok.v ++ [.c],73+22*k,⟨?_,?_,?_⟩,?_⟩
      · simp [inputSize,gSize,tokenSize,size_vs] <;> omega
      · simp [anom,tokenAnom,allowance,anom_vs] <;> omega
      · exact lead_vs (k+1) [.c]
      · intro r; rw [tape_vs]; exact mZ k r
    | cons x w =>
      cases x with
      | u =>
        refine lift1 (smaller (.M (k+1)) w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (id) (id) (n:=8) (m:=0) ?_ ?_ ?_
        · intro r; exact by rw [entry,entry,NestedFatal.pre_repeat_succ]; exact NestedFatal.markedU (gTape w) (pre (repeats X k) (pre Y r))
        · intro g r; exact rfl
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact hl
      | v =>
        refine lift1 (smaller (.M 0) w (smaller_len (by simp [anom,tokenAnom]) (by rfl) (by simp))) (fun r => pre (repeats Y (k+1)) r) (fun g => List.replicate (k+1) Tok.v ++ g) (n:=24+16*k) (m:=6*(k+1)) ?_ ?_ ?_
        · intro r; exact by
            rw [show 24+16*k = 14+6*k+2+10*k+8 by omega]
            change run _ (d (cons true (pre V (gTape w))) (pre (repeats X k) (pre Y r))) =
              some (d (cons true (gTape w)) (pre Y (pre (repeats Y (k+1)) r)))
            rw [← NestedFatal.pre_repeat_succ_right Y k r]
            exact NestedFatal.markedV_flush k (gTape w) r
        · intro g r; exact by rw [tape_vs]; exact restoreVs (k+1) (gTape g) r
        · intro g h
          rcases h with ⟨hs,ha,hl⟩
          refine ⟨?_,?_,?_⟩
          · simp [inputSize,gSize,tokenSize,size_vs] at hs ⊢ <;> omega
          · simp [anom,tokenAnom,allowance,anom_vs] at ha ⊢ <;> omega
          · exact lead_vs k g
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
          · refine Or.inr ⟨List.replicate (k+1) Tok.v ++ g,5+t+(4+16*k)+s+6*(k+1),⟨?_,?_,lead_vs k g⟩,?_⟩
            · have h1 := hgood.growth
              have h2 := hgg.growth
              simp [inputSize,gSize,tokenSize,size_vs] at h1 h2 ⊢
              omega
            · have h1 := hgood.anomalies
              have h2 := hgg.anomalies
              simp [allowance,anom,tokenAnom,anom_vs] at h1 h2 ⊢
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
          · refine Or.inr ⟨List.replicate (k+1) Tok.v ++ g,7+t+(4+16*k)+s+6*(k+1),⟨?_,?_,lead_vs k g⟩,?_⟩
            · have h1 := hgood.growth
              have h2 := hgg.growth
              simp [inputSize,gSize,tokenSize,size_vs] at h1 h2 ⊢
              omega
            · have h1 := hgood.anomalies
              have h2 := hgg.anomalies
              simp [allowance,anom,tokenAnom,anom_vs] at h1 h2 ⊢
              omega
            · intro r
              rw [tape_vs]
              exact run_comp (run_comp (run_comp (run_comp (mb (gTape w) (pre (repeats X k) (pre Y r))) (ht (pre [false,true,true] (pre (repeats X k) (pre Y r))))) (markedOddExit k (gTape h) r)) (hs (pre (repeats Y (k+1)) r))) (restoreVs (k+1) (gTape g) r)

/-- Totality of all grammar calls, including both nested continuations,
    with strict physical growth and the anomaly bound for every return. -/
theorem certify (p : Scan) (w : List Tok) : Cert p w :=
  certifyAux p w (fun q u h => certify q u)
termination_by rank p w
decreasing_by
  exact h

#print axioms certify
end Grammar
end F368
