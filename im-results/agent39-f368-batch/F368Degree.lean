import F368GrammarRules
import F368Polynomial
namespace F368.Degree
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def bHead : List Tok → Nat
  | .b::_ => 1
  | _ => 0

theorem bHead_le (s : List Tok) : bHead s ≤ 1 := by
  cases s with
  | nil => decide
  | cons x s => cases x <;> simp [bHead]

theorem split_normal (g : List Tok) : uvLead (splitBlocks g).2 = false := by
  induction g with
  | nil => rfl
  | cons x g ih => cases x <;> simpa [splitBlocks,uvLead] using ih

theorem split_of_normal (g : List Tok) (h : uvLead g = false) : splitBlocks g = ([],g) := by
  cases g with
  | nil => rfl
  | cons x g => cases x <;> simp_all [uvLead,splitBlocks]

theorem split_empty_normal (g : List Tok) (h : (splitBlocks g).1 = []) : uvLead g = false := by
  cases g with
  | nil => rfl
  | cons x g => cases x <;> simp_all [uvLead,splitBlocks]

def PendingShape (s g : List Tok) : Prop :=
  ∃ t, g = .u::t ∧ (uvLead t = false → bHead t ≤ bHead s)

def CleanShape (s g : List Tok) : Prop :=
  uvLead g = false → bHead s = 1 ∧ bHead g = 0

theorem addFour_pending_shape (s g : List Tok) (h : bLead g = true) :
    PendingShape s (addFour g) := by
  induction g with
  | nil => simp [bLead] at h
  | cons x g ih =>
    cases x with
    | u =>
      obtain ⟨t,ht,_⟩ := ih h
      exact ⟨.u::t,by simp [addFour,ht],by simp [uvLead]⟩
    | v => exact ⟨.capB::g,rfl,by simp [bHead]⟩
    | capB => exact ⟨.u::.b::g,rfl,by simp [uvLead]⟩
    | c => simp [bLead] at h
    | b => exact ⟨.v::g,rfl,by simp [uvLead]⟩

theorem eval_pending_shape (f : Nat) (s : List Tok) (hn : uvLead s = false)
    (c : CertifiedReturn .P s) (h : evalCert f .P s = some c) : PendingShape s c.out := by
  cases f with
  | zero => simp [evalCert] at h
  | succ f =>
    cases s with
    | nil =>
      simp only [evalCert,Option.some.injEq] at h
      rw [← h]
      exact ⟨[.capB],rfl,by simp [bHead]⟩
    | cons x s =>
      cases x with
      | u => simp [uvLead] at hn
      | v => simp [uvLead] at hn
      | capB =>
        cases e : evalCert f .D s with
        | none => simp [evalCert,e] at h
        | some g =>
          simp [evalCert,e] at h
          rw [← h]
          exact ⟨.capB::g.out,rfl,by simp [bHead]⟩
      | c =>
        cases e : evalCert f .E s with
        | none => simp [evalCert,e] at h
        | some g =>
          cases e' : evalCert f .D g.out with
          | none => simp [evalCert,e,e'] at h
          | some j =>
            by_cases hb : bLead j.out = true
            · simp [evalCert,e,e',hb] at h
              rw [← h]
              exact addFour_pending_shape _ _ hb
            · simp [evalCert,e,e',hb] at h
      | b =>
        cases e : evalCert f .D s with
        | none => simp [evalCert,e] at h
        | some g =>
          simp [evalCert,e] at h
          rw [← h]
          exact ⟨.b::g.out,rfl,by simp [bHead]⟩

theorem eval_clean_shape (f : Nat) (s : List Tok) (hn : uvLead s = false)
    (c : CertifiedReturn .D s) (h : evalCert f .D s = some c) : CleanShape s c.out := by
  cases f with
  | zero => simp [evalCert] at h
  | succ f =>
    cases s with
    | nil =>
      simp only [evalCert,Option.some.injEq] at h
      rw [← h]
      simp [CleanShape,uvLead]
    | cons x s =>
      cases x with
      | u => simp [uvLead] at hn
      | v => simp [uvLead] at hn
      | capB =>
        cases e : evalCert f .E s with
        | none => simp [evalCert,e] at h
        | some g =>
          simp [evalCert,e] at h
          rw [← h]
          simp [CleanShape,liftReturn,uvLead]
      | c =>
        simp only [evalCert,Option.some.injEq] at h
        rw [← h]
        simp [CleanShape,uvLead]
      | b =>
        simp only [evalCert,Option.some.injEq] at h
        rw [← h]
        simp [CleanShape,bHead]

theorem pending_split {s g : List Tok} (h : PendingShape s g) :
    0 < (splitBlocks g).1.length ∧
    ((splitBlocks g).1.length = 1 →
      (splitBlocks g).1 = [false] ∧ bHead (splitBlocks g).2 ≤ bHead s) := by
  obtain ⟨t,rfl,ht⟩ := h
  constructor
  · simp [splitBlocks]
  · intro hlen
    have he : (splitBlocks t).1 = [] := by
      simp [splitBlocks] at hlen
      simpa using hlen
    have hn := split_empty_normal t he
    have hs := split_of_normal t hn
    simp [splitBlocks,hs,ht hn]

theorem clean_split {s g : List Tok} (h : CleanShape s g)
    (he : (splitBlocks g).1.length = 0) : bHead s = 1 ∧ bHead (splitBlocks g).2 = 0 := by
  have hn := split_empty_normal g (List.length_eq_zero_iff.mp he)
  rw [split_of_normal g hn]
  exact h hn

-- The degree is the number of regular prefix blocks (the monic sentinel is omitted).
theorem scan_length (p : Bool) (w : List Bool) :
    (blockScan p w).out.length + (blockScan p w).phase.toNat = w.length + p.toNat := by
  induction w generalizing p with
  | nil => simp [blockScan]
  | cons b w ih =>
    have hh := ih (blockOne p b).phase
    cases p <;> cases b <;> simp [blockScan,blockOne] at hh ⊢ <;> omega

def zeros (w : List Bool) : Nat := (w.reverse.takeWhile (!·)).length

theorem zeros_le (w : List Bool) : zeros w ≤ w.length := by
  have aux (u : List Bool) : (u.takeWhile (!·)).length ≤ u.length := by
    induction u with
    | nil => simp
    | cons b u ih => cases b <;> simp_all
  simpa [zeros] using aux w.reverse

@[simp] theorem zeros_false (w : List Bool) : zeros (w++[false]) = zeros w + 1 := by
  simp [zeros]

@[simp] theorem zeros_true (w : List Bool) : zeros (w++[true]) = 0 := by
  simp [zeros]

theorem pending_zeros (w : List Bool) (h : (blockScan false w).phase = true) :
    zeros w ≤ zeros (blockScan false w).out := by
  induction w using snocInduction with
  | h0 => simp [blockScan] at h
  | h w b ih =>
    cases b with
    | true => simp
    | false =>
      have hp : (blockScan false w).phase = true := by
        rw [blockScan_append] at h
        cases e : (blockScan false w).phase <;> simp [blockScan,blockOne,e] at h ⊢
      rw [blockScan_append]
      simp [blockScan,blockOne,hp]
      exact ih hp

def credit (w : List Bool) (s : List Tok) : Nat :=
  zeros w + (w.length+1)*(1-bHead s)

def height (w : List Bool) (s : List Tok) : Nat :=
  w.length*(w.length+1) + credit w s

theorem credit_le (w : List Bool) (s : List Tok) : credit w s ≤ 2*w.length+1 := by
  have hz := zeros_le w
  have hb : 1-bHead s ≤ 1 := by omega
  have hm := Nat.mul_le_mul_left (w.length+1) hb
  simp [credit] at hm ⊢
  omega

theorem height_of_length_lt (w v : List Bool) (s t : List Tok) (h : w.length < v.length) :
    height w s < height v t := by
  have h1 : w.length+1 ≤ v.length := by omega
  have h2 : w.length+2 ≤ v.length+1 := by omega
  have hm := Nat.mul_le_mul h1 h2
  have hc := credit_le w s
  have he : (w.length+1)*(w.length+2) = w.length*(w.length+1)+2*w.length+2 := by
    simp [Nat.add_mul,Nat.mul_add]
    omega
  rw [he] at hm
  unfold height
  omega

/-- A normalized return's shape alone suffices for strict growth of the rank. -/
def Step (a b : List Bool × List Tok) : Prop :=
  ∃ g : List Tok,
    (if (blockScan false a.1).phase then PendingShape a.2 g else CleanShape a.2 g) ∧
    b = ((blockScan false a.1).out ++ (splitBlocks g).1,(splitBlocks g).2)

theorem step_growth {w v : List Bool} {s t : List Tok} (h : Step (w,s) (v,t)) :
    w.length ≤ v.length ∧ height w s < height v t ∧ uvLead t = false := by
  obtain ⟨g,hg,he⟩ := h
  have hv : v = (blockScan false w).out ++ (splitBlocks g).1 := congrArg Prod.fst he
  have ht : t = (splitBlocks g).2 := congrArg Prod.snd he
  have hl := scan_length false w
  have hn : uvLead t = false := ht ▸ split_normal g
  have hlen : v.length = (blockScan false w).out.length + (splitBlocks g).1.length := by
    rw [hv,List.length_append]
  have hd : w.length ≤ v.length := by
    cases hp : (blockScan false w).phase
    · simp [hp] at hl
      omega
    · simp [hp] at hg hl
      have hs := (pending_split hg).1
      omega
  refine ⟨hd,?_,hn⟩
  by_cases hlt : w.length < v.length
  · exact height_of_length_lt w v s t hlt
  · have hde : v.length = w.length := by omega
    have hcr : credit w s < credit v t := by
      cases hp : (blockScan false w).phase
      · simp [hp] at hl hg
        have hm : (splitBlocks g).1.length = 0 := by omega
        obtain ⟨hb,hb'⟩ := clean_split hg hm
        rw [← ht] at hb'
        have hz := zeros_le w
        simp [credit,hb,hb',hde]
        omega
      · simp [hp] at hl hg
        have hm : (splitBlocks g).1.length = 1 := by omega
        obtain ⟨hb,hb'⟩ := (pending_split hg).2 hm
        rw [← ht] at hb'
        have hz := pending_zeros w hp
        have hz' : zeros v = zeros (blockScan false w).out + 1 := by rw [hv,hb,zeros_false]
        have hb'' : 1-bHead s ≤ 1-bHead t := by omega
        have hmul := Nat.mul_le_mul_left (w.length+1) hb''
        unfold credit
        rw [hde]
        omega
    unfold height
    rw [hde]
    omega

theorem step_eval (f : Nat) (w : List Bool) (s : List Tok) (hn : uvLead s = false)
    (c : CertifiedReturn (scanPhase (blockScan false w).phase) s)
    (h : evalCert f (scanPhase (blockScan false w).phase) s = some c) :
    Step (w,s) ((blockScan false w).out ++ (splitBlocks c.out).1,(splitBlocks c.out).2) := by
  have hs (p : Bool) (d : CertifiedReturn (scanPhase p) s)
      (hd : evalCert f (scanPhase p) s = some d) :
      if p then PendingShape s d.out else CleanShape s d.out := by
    cases p
    · exact eval_clean_shape f s hn d hd
    · exact eval_pending_shape f s hn d hd
  exact ⟨c.out,hs _ c h,rfl⟩

def Path : Nat → (List Bool × List Tok) → (List Bool × List Tok) → Prop
  | 0,a,b => a=b
  | n+1,a,b => ∃ c, Step a c ∧ Path n c b

theorem path_height {n : Nat} {a b : List Bool × List Tok} (h : Path n a b) :
    n + height a.1 a.2 ≤ height b.1 b.2 := by
  induction n generalizing a with
  | zero =>
    change a=b at h
    subst a
    simp
  | succ n ih =>
    obtain ⟨c,hac,hcb⟩ := h
    have hs := (step_growth hac).2.1
    have hr := ih hcb
    omega

theorem path_length {n : Nat} {a b : List Bool × List Tok} (h : Path n a b) :
    a.1.length ≤ b.1.length := by
  induction n generalizing a with
  | zero => change a=b at h; subst a; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨c,hac,hcb⟩ := h
    exact Nat.le_trans (step_growth hac).1 (ih hcb)

theorem path_bound {n : Nat} {a b : List Bool × List Tok} (h : Path n a b) :
    n + height a.1 a.2 ≤ b.1.length*(b.1.length+1)+2*b.1.length+1 := by
  have hh := path_height h
  have hc := credit_le b.1 b.2
  unfold height at hh ⊢
  omega

theorem root_bound {n : Nat} {b : List Bool × List Tok} (h : Path n ([],[]) b) :
    n ≤ b.1.length*(b.1.length+1)+2*b.1.length := by
  have hh := path_bound h
  change n+1 ≤ _ at hh
  omega

theorem no_cycle {n : Nat} {a : List Bool × List Tok} (h : Path (n+1) a a) : False := by
  have hh := path_height h
  omega

/-- Every infinite sequence of shape-allowed successful returns has unbounded degree. -/
theorem unbounded_degree (a : Nat → List Bool × List Tok)
    (h : ∀ i, Step (a i) (a (i+1))) (D : Nat) : ∃ i, D < (a i).1.length := by
  have hp : ∀ i, i + height (a 0).1 (a 0).2 ≤ height (a i).1 (a i).2 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := (step_growth (h i)).2.1
      omega
  let i := D*(D+1)+2*D+2
  refine ⟨i,?_⟩
  by_cases ht : D < (a i).1.length
  · exact ht
  have he := Nat.le_of_not_gt ht
  have hm := Nat.mul_le_mul he (show (a i).1.length+1 ≤ D+1 by omega)
  have hc := credit_le (a i).1 (a i).2
  have hh := hp i
  unfold height at hh
  dsimp [i] at hh he hm hc ⊢
  omega

#print axioms step_growth
#print axioms step_eval
#print axioms root_bound
#print axioms unbounded_degree
end F368.Degree
