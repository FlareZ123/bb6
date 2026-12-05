import PairedGapSweep
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Only phases that arise at right exits. -/
inductive Phase where | a | b | c
deriving DecidableEq, Repr
def Phase.q : Phase → Q
  | .a => A | .b => B | .c => C

def foldWord {α : Type} (pre : Bool → α → α) : List Bool → α → α
  | [], a => a
  | b::W, a => pre b (foldWord pre W a)

structure Contract (α : Type) where
  good : Prop
  post : Phase → α → Prop

/-- An abstract contract may be nondeterministic. Postconditions are
    overapproximations, and are required only on good inputs. -/
def Contract.Refines {α : Type} (c d : Contract α) : Prop :=
  c.good → d.good ∧ ∀ p a, d.post p a → c.post p a

def Contract.Then {α : Type} (c d : Contract α)
    (k : Phase → α → Contract α) : Prop :=
  c.good → d.good ∧ ∀ p a, d.post p a →
    (k p a).good ∧ ∀ q z, (k p a).post q z → c.post q z

def normalClass {α : Type} (pre : Bool → α → α) (p : Phase) (a : α) : α :=
  match p with
  | .a => pre true a
  | .b => a
  | .c => pre true (pre true a)

structure ExitAlgebra (v : Variant) (α : Type) where
  empty : α
  pre : Bool → α → α
  zero_empty : pre false empty = empty
  e : α → Contract α
  s : Phase → α → List Bool → Contract α
  sec : α → Prop
  e00 : ∀ a, (e (foldWord pre [false,false] a)).good →
    (e (foldWord pre [false,false] a)).post .c (foldWord pre [false,true] a)
  e11 : ∀ a, (e (foldWord pre [true,true] a)).good →
    (e (foldWord pre [true,true] a)).post .b (foldWord pre [true,false] a)
  e10100 : ∀ a, (e (foldWord pre [true,false,true,false,false] a)).good →
    (e (foldWord pre [true,false,true,false,false] a)).post .c
      (foldWord pre [false,true,false,true,true] a)
  e100RA : v = .RA → ∀ a, (e (foldWord pre [true,false,false] a)).good →
    (e (foldWord pre [true,false,false] a)).post .a (foldWord pre [true,false,true] a)
  e100RD : v = .RD → ∀ a, (e (foldWord pre [true,false,false] a)).good →
    (e (foldWord pre [true,false,false] a)).post .b (foldWord pre [true,false,true] a)
  e1011 : ∀ a, ¬ (e (foldWord pre [true,false,true,true] a)).good
  eX : ∀ a, Contract.Then (e (foldWord pre [false,true] a)) (e a)
    (fun p u => s p u [false,true])
  eJ : ∀ a, Contract.Then (e (foldWord pre [true,false,true,false,true] a)) (e a)
    (fun p u => s p u [false,false,true,true,false])
  eLB : v = .LB → ∀ a, Contract.Then (e (foldWord pre [true,false,false] a)) (e a)
    (fun p u => s p u [true,true,false])
  snil : ∀ p a, (s p a []).good → (s p a []).post p a
  sa0 : ∀ a P, Contract.Refines (s .a a (false::P)) (s .b (pre true a) P)
  sa1 : ∀ a P, Contract.Refines (s .a a (true::P)) (s .c (pre false a) P)
  sc0 : ∀ a P, Contract.Refines (s .c a (false::P)) (s .a (pre true a) P)
  sb : ∀ b a P, Contract.Then (s .b a (b::P)) (e (pre b a))
    (fun p u => s p u P)
  sc1 : ∀ a P, Contract.Then (s .c a (true::P)) (e a)
    (fun p u => s p u (false::P))
  secStep : ∀ a, sec a → (e (pre false a)).good ∧
    ∀ p u, (e (pre false a)).post p u → sec (normalClass pre p u)

def ExitAlgebra.cls {α : Type} {v : Variant} (M : ExitAlgebra v α) (W : List Bool) : α :=
  foldWord M.pre W M.empty

@[simp] theorem cls_nil {α : Type} {v : Variant} (M : ExitAlgebra v α) :
    M.cls [] = M.empty := rfl
@[simp] theorem cls_cons {α : Type} {v : Variant} (M : ExitAlgebra v α) (b : Bool) (W : List Bool) :
    M.cls (b::W) = M.pre b (M.cls W) := rfl
@[simp] theorem cls_zero_nil {α : Type} {v : Variant} (M : ExitAlgebra v α) :
    M.cls [false] = M.empty := M.zero_empty
@[simp] theorem fold_nil {α : Type} (pre : Bool → α → α) (a : α) :
    foldWord pre [] a = a := rfl
@[simp] theorem fold_cons {α : Type} (pre : Bool → α → α) (b : Bool) (W : List Bool) (a : α) :
    foldWord pre (b::W) a = pre b (foldWord pre W a) := rfl

/-- A finite time window either completes without halting, or returns
    earlier to a continuation satisfying its abstract postcondition.
    Unlike a total-return specification, this also admits infinite local
    excursions; it is sufficient for proving nonhalting. -/
def Budget (v : Variant) (n lo : Nat) (c : Cfg) (post : Cfg → Prop) : Prop :=
  (∃ d, run v n c = some d) ∨
  (∃ k d, lo ≤ k ∧ k ≤ n ∧ run v k c = some d ∧ post d)

theorem defined_prefix (v : Variant) {n m : Nat} {c d : Cfg}
    (h : run v m c = some d) (hn : n ≤ m) : ∃ e, run v n c = some e := by
  have he : n+(m-n)=m := by omega
  rw [← he] at h
  change iter (step v) (n+(m-n)) c = some d at h
  rw [iter_add] at h
  cases h' : run v n c with
  | none => simp [h'] at h
  | some e => exact ⟨e,rfl⟩

theorem budget_map {v : Variant} {n lo lo' : Nat} {c : Cfg} {P P' : Cfg → Prop}
    (h : Budget v n lo c P) (hl : lo' ≤ lo) (hp : ∀ d, P d → P' d) :
    Budget v n lo' c P' := by
  rcases h with h | ⟨k,d,hlo,hkn,hr,hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨k,d,by omega,hkn,hr,hp d hd⟩

theorem budget_exact {v : Variant} {n lo k : Nat} {c d : Cfg} {P : Cfg → Prop}
    (h : run v k c = some d) (hl : lo ≤ k) (hp : P d) : Budget v n lo c P := by
  by_cases hn : k ≤ n
  · exact Or.inr ⟨k,d,hl,hn,h,hp⟩
  · exact Or.inl (defined_prefix v h (by omega))

theorem budget_bind {v : Variant} {n lo1 lo2 : Nat} {c : Cfg} {P Q : Cfg → Prop}
    (h : Budget v n lo1 c P)
    (next : ∀ k d, lo1 ≤ k → k ≤ n → P d → Budget v (n-k) lo2 d Q) :
    Budget v n (lo1+lo2) c Q := by
  rcases h with h | ⟨k,d,hlo,hkn,hr,hp⟩
  · exact Or.inl h
  · rcases next k d hlo hkn hp with ⟨e,he⟩ | ⟨j,e,hjl,hjk,hje,hq⟩
    · have hrun := chain v hr he
      rw [show k+(n-k)=n by omega] at hrun
      exact Or.inl ⟨e,hrun⟩
    · exact Or.inr ⟨k+j,e,by omega,by omega,chain v hr hje,hq⟩

theorem budget_launch {v : Variant} {n lo k : Nat} {c d : Cfg} {P : Cfg → Prop}
    (h : run v k c = some d) (hl : lo ≤ k)
    (next : k ≤ n → Budget v (n-k) 0 d P) : Budget v n lo c P := by
  by_cases hk : k ≤ n
  · rcases next hk with ⟨e,he⟩ | ⟨j,e,_,hj,hje,hp⟩
    · have hrun := chain v h he
      rw [show k+(n-k)=n by omega] at hrun
      exact Or.inl ⟨e,hrun⟩
    · exact Or.inr ⟨k+j,e,by omega,by omega,chain v h hje,hp⟩
  · exact Or.inl (defined_prefix v h (by omega))

def ExitAlgebra.post {α : Type} {v : Variant} (M : ExitAlgebra v α)
    (c : Contract α) (R : List Bool) (d : Cfg) : Prop :=
  ∃ (p : Phase) (U : List Bool), d = rc p.q U R ∧ c.post p (M.cls U)

theorem post_map {α : Type} {v : Variant} (M : ExitAlgebra v α)
    {c c' : Contract α} (R : List Bool) (h : ∀ p a, c.post p a → c'.post p a)
    {d : Cfg} : M.post c R d → M.post c' R d := by
  rintro ⟨p,U,rfl,hp⟩
  exact ⟨p,U,rfl,h p _ hp⟩

def EBound {α : Type} {v : Variant} (M : ExitAlgebra v α) (n : Nat) : Prop :=
  ∀ W R, (M.e (M.cls W)).good →
    Budget v n 1 (lc B W R) (M.post (M.e (M.cls W)) R)

def SBound {α : Type} {v : Variant} (M : ExitAlgebra v α) (n : Nat) : Prop :=
  ∀ p U P R, (M.s p (M.cls U) P).good →
    Budget v n 0 (rc p.q U (P++R)) (M.post (M.s p (M.cls U) P) R)

theorem exact_exit_budget {α : Type} {v : Variant} (M : ExitAlgebra v α)
    {n k : Nat} {W R U : List Bool} (p : Phase)
    (hk : 0 < k) (hr : run v k (lc B W R) = some (rc p.q U R))
    (hp : (M.e (M.cls W)).post p (M.cls U)) :
    Budget v n 1 (lc B W R) (M.post (M.e (M.cls W)) R) :=
  budget_exact hr (by omega) ⟨p,U,rfl,hp⟩

/-- Compose a recursive B exit and its continuation within a finite window.
    The caller may use any bounds, including one obtained by induction on
    primitive time rather than on a syntactic tape rank. -/
theorem budget_after_exit {α : Type} {v : Variant} (M : ExitAlgebra v α)
    (n : Nat) (W P R : List Bool) (c : Contract α)
    (hseq : Contract.Then c (M.e (M.cls W)) (fun p u => M.s p u P))
    (hg : c.good) (he : EBound M n)
    (hs : ∀ m, m < n → SBound M m) :
    Budget v n 1 (lc B W (P++R)) (M.post c R) := by
  obtain ⟨hgood,hpost⟩ := hseq hg
  have h := he W (P++R) hgood
  have hh : Budget v n (1+0) (lc B W (P++R)) (M.post c R) := by
    apply budget_bind h
    intro k d hk hkn hd
    rcases hd with ⟨p,U,rfl,hu⟩
    obtain ⟨hsg,hsp⟩ := hpost p _ hu
    have hscan := hs (n-k) (by omega) p U P R hsg
    exact budget_map hscan (Nat.le_refl _) (fun e => post_map M R hsp)
  exact hh

theorem budget_wrap {α : Type} {v : Variant} (M : ExitAlgebra v α)
    {n k lo : Nat} {c : Cfg} (W P R : List Bool) (ct : Contract α)
    (hk : 0 < k) (hlo : lo ≤ k)
    (launch : run v k c = some (lc B W (P++R)))
    (hseq : Contract.Then ct (M.e (M.cls W)) (fun p u => M.s p u P))
    (hg : ct.good) (ih : ∀ m, m < n → EBound M m ∧ SBound M m) :
    Budget v n lo c (M.post ct R) := by
  apply budget_launch launch hlo
  intro hkn
  have h := budget_after_exit M (n-k) W P R ct hseq hg
    (ih (n-k) (by omega)).1 (fun m hm => (ih m (by omega)).2)
  exact budget_map h (by omega) (fun _ x => x)

theorem budget_direct_scan {α : Type} {v : Variant} (M : ExitAlgebra v α)
    {n : Nat} {c : Cfg} (p : Phase) (U P R : List Bool) (ct : Contract α)
    (launch : run v 1 c = some (rc p.q U (P++R)))
    (href : Contract.Refines ct (M.s p (M.cls U) P))
    (hg : ct.good) (ih : ∀ m, m < n → EBound M m ∧ SBound M m) :
    Budget v n 0 c (M.post ct R) := by
  apply budget_launch launch (by omega)
  intro hkn
  obtain ⟨hgood,hpost⟩ := href hg
  have hh := (ih (n-1) (by omega)).2 p U P R hgood
  exact budget_map hh (Nat.le_refl _) (fun d => post_map M R hpost)

theorem budget_e_cases {α : Type} {v : Variant} (M : ExitAlgebra v α)
    (n : Nat) (ih : ∀ m, m < n → EBound M m ∧ SBound M m) : EBound M n := by
  intro W R h
  match W with
  | [] =>
    apply exact_exit_budget M .c (k:=3) (U:=[false,true]) (by omega) (by rfl)
    simpa [M.zero_empty] using M.e00 M.empty (by simpa [M.zero_empty] using h)
  | [false] =>
    apply exact_exit_budget M .c (k:=3) (U:=[false,true]) (by omega) (by rfl)
    simpa [M.zero_empty] using M.e00 M.empty (by simpa [M.zero_empty] using h)
  | [true] =>
    cases v with
    | RA =>
      apply exact_exit_budget M .a (k:=5) (U:=[true,false,true]) (by omega) (by rfl)
      simpa [M.zero_empty] using M.e100RA rfl M.empty (by simpa [M.zero_empty] using h)
    | RD =>
      apply exact_exit_budget M .b (k:=5) (U:=[true,false,true]) (by omega) (by rfl)
      simpa [M.zero_empty] using M.e100RD rfl M.empty (by simpa [M.zero_empty] using h)
    | LB =>
      apply budget_wrap M (k:=3) [] [true,true,false] R (M.e (M.cls [true])) (by omega) (by omega) (by rfl) _ h ih
      simpa [M.zero_empty, ExitAlgebra.cls] using M.eLB rfl M.empty
  | [true,false] =>
    cases v with
    | RA =>
      apply exact_exit_budget M .a (k:=5) (U:=[true,false,true]) (by omega) (by rfl)
      simpa [M.zero_empty] using M.e100RA rfl M.empty (by simpa [M.zero_empty] using h)
    | RD =>
      apply exact_exit_budget M .b (k:=5) (U:=[true,false,true]) (by omega) (by rfl)
      simpa [M.zero_empty] using M.e100RD rfl M.empty (by simpa [M.zero_empty] using h)
    | LB =>
      apply budget_wrap M (k:=3) [] [true,true,false] R (M.e (M.cls [true,false])) (by omega) (by omega) (by rfl) _ h ih
      simpa [M.zero_empty, ExitAlgebra.cls] using M.eLB rfl M.empty
  | [true,false,true] =>
    apply exact_exit_budget M .c (k:=19) (U:=[false,true,false,true,true]) (by omega) (by cases v <;> rfl)
    simpa [M.zero_empty] using M.e10100 M.empty (by simpa [M.zero_empty] using h)
  | [true,false,true,false] =>
    apply exact_exit_budget M .c (k:=19) (U:=[false,true,false,true,true]) (by omega) (by cases v <;> rfl)
    simpa [M.zero_empty] using M.e10100 M.empty (by simpa [M.zero_empty] using h)
  | false::false::T =>
    exact exact_exit_budget M .c (k:=3) (U:=false::true::T) (by omega) (by rfl) (M.e00 (M.cls T) h)
  | true::true::T =>
    exact exact_exit_budget M .b (k:=3) (U:=true::false::T) (by omega) (by rfl) (M.e11 (M.cls T) h)
  | true::false::false::T =>
    cases v with
    | RA => exact exact_exit_budget M .a (k:=5) (U:=true::false::true::T) (by omega) (by rfl) (M.e100RA rfl (M.cls T) h)
    | RD => exact exact_exit_budget M .b (k:=5) (U:=true::false::true::T) (by omega) (by rfl) (M.e100RD rfl (M.cls T) h)
    | LB =>
      exact budget_wrap M (k:=3) T [true,true,false] R _ (by omega) (by omega) (by rfl)
        (M.eLB rfl (M.cls T)) h ih
  | true::false::true::true::T =>
    exact False.elim (M.e1011 (M.cls T) h)
  | true::false::true::false::false::T =>
    exact exact_exit_budget M .c (k:=19) (U:=false::true::false::true::true::T) (by omega) (by cases v <;> rfl) (M.e10100 (M.cls T) h)
  | true::false::true::false::true::T =>
    exact budget_wrap M (k:=5) T [false,false,true,true,false] R _ (by omega) (by omega) (by rfl)
      (M.eJ (M.cls T)) h ih
  | false::true::T =>
    exact budget_wrap M (k:=2) T [false,true] R _ (by omega) (by omega) (by rfl)
      (M.eX (M.cls T)) h ih

theorem budget_e_s_all {α : Type} {v : Variant} (M : ExitAlgebra v α) (n : Nat) :
    EBound M n ∧ SBound M n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have he := budget_e_cases M n ih
    refine ⟨he,?_⟩
    intro p U P R h
    cases P with
    | nil =>
      exact budget_exact (k:=0) (by rfl) (by omega)
        ⟨p,U,rfl,M.snil p (M.cls U) h⟩
    | cons b P =>
      cases p with
      | a =>
        cases b with
        | false =>
          exact budget_direct_scan M .b (true::U) P R _ (by rfl) (M.sa0 (M.cls U) P) h ih
        | true =>
          exact budget_direct_scan M .c (false::U) P R _ (by rfl) (M.sa1 (M.cls U) P) h ih
      | c =>
        cases b with
        | false =>
          exact budget_direct_scan M .a (true::U) P R _ (by rfl) (M.sc0 (M.cls U) P) h ih
        | true =>
          exact budget_wrap M (k:=1) U (false::P) R _ (by omega) (by omega) (by rfl)
            (M.sc1 (M.cls U) P) h ih
      | b =>
        have hh := budget_after_exit M n (b::U) P R _ (M.sb b (M.cls U) P) h he
          (fun m hm => (ih m hm).2)
        exact budget_map hh (by omega) (fun d hd => hd)

def normalWord (p : Phase) (U : List Bool) : List Bool :=
  match p with
  | .a => true::U
  | .b => U
  | .c => true::true::U

def normalTime (p : Phase) : Nat :=
  match p with | .a => 1 | .b => 0 | .c => 2

theorem normal_run (v : Variant) (p : Phase) (U : List Bool) :
    run v (normalTime p) (rc p.q U []) = some (rc B (normalWord p U) []) := by
  cases p <;> rfl

theorem normal_cls {α : Type} {v : Variant} (M : ExitAlgebra v α) (p : Phase) (U : List Bool) :
    M.cls (normalWord p U) = normalClass M.pre p (M.cls U) := by
  cases p <;> rfl

/-- A checked finite algebra certifies every primitive time, not merely
    a bounded macro trace. No assumption of finite exit termination. -/
theorem algebra_section_defined {α : Type} {v : Variant} (M : ExitAlgebra v α) (n : Nat)
    (W : List Bool) (hw : M.sec (M.cls W)) :
    ∃ c, run v n (rc B W []) = some c := by
  induction n using Nat.strongRecOn generalizing W with
  | ind n ih =>
    obtain ⟨hg,hpost⟩ := M.secStep (M.cls W) hw
    have h := (budget_e_s_all M n).1 (false::W) [] hg
    rcases h with h | ⟨k,d,hk,hkn,hr,hd⟩
    · exact h
    · rcases hd with ⟨p,U,rfl,hu⟩
      have hn := normal_run v p U
      have hrun := chain v hr hn
      by_cases hlt : n ≤ k+normalTime p
      · exact defined_prefix v hrun hlt
      · have hs : M.sec (M.cls (normalWord p U)) := by
          rw [normal_cls]
          exact hpost p _ hu
        obtain ⟨c,hc⟩ := ih (n-(k+normalTime p)) (by omega) (normalWord p U) hs
        have hh := chain v hrun hc
        rw [show k+normalTime p+(n-(k+normalTime p))=n by omega] at hh
        exact ⟨c,hh⟩

theorem algebra_seed_A {α : Type} {v : Variant} (M : ExitAlgebra v α)
    (hs : M.sec (M.cls [true,true,false,true,false,true])) (n : Nat) :
    ∃ c, run v n (blank A)=some c := by
  by_cases hn : n ≤ 10
  · exact defined_prefix v (seed_A v) hn
  · obtain ⟨d,hd⟩ := algebra_section_defined M (n-10) _ hs
    have h := chain v (seed_A v) hd
    rw [show 10+(n-10)=n by omega] at h
    exact ⟨d,h⟩

theorem algebra_seed_B {α : Type} {v : Variant} (M : ExitAlgebra v α)
    (hs : M.sec (M.cls [true,true,false,true])) (n : Nat) :
    ∃ c, iter (stepWith (mirrorTable v)) n (blank A)=some c := by
  have hb : ∃ c, run v n (blank B)=some c := by
    by_cases hn : n ≤ 5
    · exact defined_prefix v (seed_B v) hn
    · obtain ⟨d,hd⟩ := algebra_section_defined M (n-5) _ hs
      have h := chain v (seed_B v) hd
      rw [show 5+(n-5)=n by omega] at h
      exact ⟨d,h⟩
  obtain ⟨d,hd⟩ := hb
  have hm := mirror_run v n (blank B)
  rw [hd] at hm
  exact ⟨mirrorCfg d,hm⟩

#print axioms budget_e_s_all
#print axioms algebra_section_defined
#print axioms algebra_seed_A
#print axioms algebra_seed_B
end BB6.Agent43.PairedGapSweep
