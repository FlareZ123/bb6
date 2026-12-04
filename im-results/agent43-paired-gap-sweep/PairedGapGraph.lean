import PairedGapOneCarry
import ResetReduction
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- All legal forward left-sweep paths. Input is in nearest-first order;
    the emitted right word is in reverse edge order. -/
inductive LeftPath : Q → Q → List Bool → List Bool → Nat → Prop
  | nil (q : Q) : LeftPath q q [] [] 0
  | bx {p L R n} : LeftPath B p L R n →
      LeftPath B p (x++L) (R++x) (2+n)
  | byEdge {p L R n} : LeftPath D p L R n →
      LeftPath B p (y++L) (R++[false,false,true]) (3+n)
  | dx {p L R n} : LeftPath F p L R n →
      LeftPath D p (x++L) (R++[true,true]) (2+n)
  | fx {p L R n} : LeftPath B p L R n →
      LeftPath F p (x++L) (R++[false,false]) (2+n)
  | fy {p L R n} : LeftPath D p L R n →
      LeftPath F p (y++L) (R++[false,false,false]) (3+n)

theorem leftPath_run (v : Variant) {q p : Q} {L R : List Bool} {n : Nat}
    (h : LeftPath q p L R n) (W T : List Bool) :
    run v n (lc q (L++W) T) = some (lc p W (R++T)) := by
  induction h generalizing T with
  | nil q => rfl
  | @bx p L R n h ih =>
    have h1 : run v 2 (lc B ((x++L)++W) T) =
        some (lc B (L++W) (x++T)) := by rfl
    simpa only [List.append_assoc] using chain v h1 (ih (x++T))
  | @byEdge p L R n h ih =>
    have h1 : run v 3 (lc B ((y++L)++W) T) =
        some (lc D (L++W) ([false,false,true]++T)) := by rfl
    simpa only [List.append_assoc] using chain v h1 (ih ([false,false,true]++T))
  | @dx p L R n h ih =>
    have h1 : run v 2 (lc D ((x++L)++W) T) =
        some (lc F (L++W) ([true,true]++T)) := by rfl
    simpa only [List.append_assoc] using chain v h1 (ih ([true,true]++T))
  | @fx p L R n h ih =>
    have h1 : run v 2 (lc F ((x++L)++W) T) =
        some (lc B (L++W) ([false,false]++T)) := by rfl
    simpa only [List.append_assoc] using chain v h1 (ih ([false,false]++T))
  | @fy p L R n h ih =>
    have h1 : run v 3 (lc F ((y++L)++W) T) =
        some (lc D (L++W) ([false,false,false]++T)) := by rfl
    simpa only [List.append_assoc] using chain v h1 (ih ([false,false,false]++T))

inductive LeftInit where
  | single | double | special | specialDouble
deriving Repr, DecidableEq

def LeftInit.word : LeftInit → List Bool
  | .single => [true]
  | .double => [true,true]
  | .special => [true,false,false,true,false,true,false,true]
  | .specialDouble => [true,false,false,true,false,true,false,true,true]

def LeftInit.out : LeftInit → List Bool
  | .single => x
  | .double => [false,false,true]
  | .special => [false,false,true,true,false,false,false,true,true,false,false,true]
  | .specialDouble => [false,false,false,true,true,false,false,false,true,true,false,false,true]

def LeftInit.state : LeftInit → Q
  | .single | .special => B
  | .double | .specialDouble => D

def LeftInit.cost : LeftInit → Nat
  | .single => 2
  | .double => 3
  | .special => 21
  | .specialDouble => 22

theorem init_run (v : Variant) (i : LeftInit) (W : List Bool) :
    run v i.cost (rc B (i.word++W) []) = some (lc i.state W i.out) := by
  cases i <;> cases v <;> rfl

theorem init_positive (i : LeftInit) : 0 < i.cost := by cases i <;> decide

/-- This covers singleton/double runs separated by one zero, with at
    least one singleton between doubles, and the guarded exceptional
    10010101 prefix (including its optional extra 1). -/
def SectionLanguage (W : List Bool) : Prop :=
  ∃ (i : LeftInit) (p : Q) (L R : List Bool) (n : Nat),
    LeftPath i.state p L R n ∧ W = i.word++L

def PathState (q : Q) : Prop := q = B ∨ q = D ∨ q = F

theorem path_start (i : LeftInit) : PathState i.state := by
  cases i <;> simp [PathState, LeftInit.state]

theorem path_end {q p : Q} {L R : List Bool} {n : Nat}
    (h : LeftPath q p L R n) (hq : PathState q) : PathState p := by
  induction h with
  | nil => exact hq
  | bx h ih => exact ih (Or.inl rfl)
  | byEdge h ih => exact ih (Or.inr (Or.inl rfl))
  | dx h ih => exact ih (Or.inr (Or.inr rfl))
  | fx h ih => exact ih (Or.inl rfl)
  | fy h ih => exact ih (Or.inr (Or.inl rfl))

/-- The state of the *forward* graph remains correlated with the state
    and complete left word of the reverse scan. These five implications
    are the only unbounded right-edge obligations. -/
structure RightGraph (v : Variant) where
  P : Q → Q → List Bool → Prop
  startB : P B C x
  startD : P D (if v = .RD then A else C) (if v = .LB then xs 3 else x)
  startF : P F B [true,true]
  bx : ∀ p U, P B p U → ∃ t Z, Scan v p U x t Z ∧ P B t Z
  byEdge : ∀ p U, P D p U →
    ∃ t Z, Scan v p U [false,false,true] t Z ∧ P B t Z
  dx : ∀ p U, P F p U →
    ∃ t Z, Scan v p U [true,true] t Z ∧ P D t Z
  fx : ∀ p U, P B p U →
    ∃ t Z, Scan v p U [false,false] t Z ∧ P F t Z
  fy : ∀ p U, P D p U →
    ∃ t Z, Scan v p U [false,false,false] t Z ∧ P F t Z
  finish : ∀ (i : LeftInit) p U, P i.state p U →
    ∃ n W, run v n (rc p U i.out) = some (rc B W []) ∧ SectionLanguage W

theorem reverse_start (v : Variant) (g : RightGraph v) (q : Q) (hq : PathState q)
    (R : List Bool) :
    ∃ n p U, run v n (lc q [] R) = some (rc p U R) ∧ g.P q p U := by
  rcases hq with rfl | rfl | rfl
  · exact ⟨3,C,x,exit_B_nil v R,g.startB⟩
  · cases v with
    | RA => exact ⟨3,C,x,rfl,g.startD⟩
    | LB => exact ⟨15,C,xs 3,rfl,g.startD⟩
    | RD => exact ⟨3,A,x,rfl,g.startD⟩
  · exact ⟨3,B,[true,true],rfl,g.startF⟩

theorem reverse_path (v : Variant) (g : RightGraph v)
    {q p : Q} {L R : List Bool} {n : Nat} (h : LeftPath q p L R n)
    (t : Q) (U : List Bool) (hp : g.P p t U) :
    ∃ t' Z, Scan v t U R t' Z ∧ g.P q t' Z := by
  induction h with
  | nil q => exact ⟨t,U,⟨0,fun _ => rfl⟩,hp⟩
  | bx h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.bx s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | byEdge h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.byEdge s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | dx h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.dx s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | fx h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.fx s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | fy h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.fy s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩

/-- Any witness for the correlated graph contracts gives an authentic
    positive ordinary-step return for every section word. -/
theorem graph_return (v : Variant) (g : RightGraph v) (W : List Bool)
    (hW : SectionLanguage W) :
    ∃ n W', 0 < n ∧ run v n (rc B W []) = some (rc B W' []) ∧
      SectionLanguage W' := by
  obtain ⟨i,p,L,R,n,h,rfl⟩ := hW
  have h1 := init_run v i L
  have h2 := leftPath_run v h [] i.out
  rw [List.append_nil] at h2
  obtain ⟨m,t,U,h3,hP⟩ := reverse_start v g p (path_end h (path_start i)) (R++i.out)
  obtain ⟨s,Z,⟨k,h4⟩,hP'⟩ := reverse_path v g h t U hP
  obtain ⟨z,W',h5,hW'⟩ := g.finish i s Z hP'
  have h6 := chain v (chain v (chain v (chain v h1 h2) h3) (h4 i.out)) h5
  exact ⟨i.cost+n+m+k+z,W',by have := init_positive i; omega,h6,hW'⟩

theorem graph_section_defined (v : Variant) (g : RightGraph v) (n : Nat) :
    ∀ W, SectionLanguage W →
    ∃ m W', n ≤ m ∧ run v m (rc B W []) = some (rc B W' []) ∧ SectionLanguage W' := by
  induction n with
  | zero => intro W hW; exact ⟨0,W,by omega,rfl,hW⟩
  | succ n ih =>
    intro W hW
    obtain ⟨m,U,hm,h1,hU⟩ := graph_return v g W hW
    obtain ⟨k,Z,hk,h2,hZ⟩ := ih U hU
    exact ⟨m+k,Z,by omega,chain v h1 h2,hZ⟩

theorem seed_A_language : SectionLanguage ([true,true]++xs 2) := by
  exact ⟨.double,B,xs 2,[false,false,true,true],4,
    LeftPath.dx (LeftPath.fx (LeftPath.nil B)),rfl⟩

theorem seed_B_language : SectionLanguage ([true,true]++xs 1) := by
  exact ⟨.double,F,xs 1,[true,true],2,LeftPath.dx (LeftPath.nil F),rfl⟩

/-- Conditional only on the explicit graph witness, all six authentic
    seeds have defined ordinary runs of every length. -/
theorem graph_six_seed_defined (v : Variant) (g : RightGraph v) (n : Nat) :
    (∃ c, run v n (blank A) = some c) ∧
    (∃ c, iter (stepWith (mirrorTable v)) n (blank A) = some c) := by
  obtain ⟨m,U,hm,h1,_⟩ := graph_section_defined v g n _ seed_A_language
  obtain ⟨k,V,hk,h2,_⟩ := graph_section_defined v g n _ seed_B_language
  have ha := chain v (seed_A v) h1
  have hb := chain v (seed_B v) h2
  rw [show 10+m=n+(10+m-n) by omega] at ha
  rw [show 5+k=n+(5+k-n) by omega] at hb
  obtain ⟨a,ha⟩ := prefix_defined v n (10+m-n) _ _ ha
  obtain ⟨b,hb⟩ := prefix_defined v n (5+k-n) _ _ hb
  have hmirror := mirror_run v n (blank B)
  rw [hb] at hmirror
  exact ⟨⟨a,ha⟩,⟨mirrorCfg b,hmirror⟩⟩

#print axioms leftPath_run
#print axioms init_run
#print axioms reverse_start
#print axioms reverse_path
#print axioms graph_return
#print axioms graph_six_seed_defined
end BB6.Agent43.PairedGapSweep
