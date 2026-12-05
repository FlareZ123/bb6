import PairedGapWrap
import PairedGapLB
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def defectRank : List Bool → Nat
  | false::true::W => defectRank W
  | _::W => 1+defectRank W
  | [] => 0

@[simp] theorem dr_nil : defectRank [] = 0 := rfl
@[simp] theorem dr_x (W : List Bool) : defectRank (false::true::W)=defectRank W := rfl
@[simp] theorem dr_one (W : List Bool) : defectRank (true::W)=1+defectRank W := by cases W <;> rfl
theorem dr_zero_upper (W : List Bool) : defectRank (false::W) ≤ defectRank W+1 := by
  cases W with
  | nil => decide
  | cons b T => cases b <;> simp [defectRank] <;> omega
theorem dr_zero_lower (W : List Bool) : defectRank W ≤ defectRank (false::W)+1 := by
  cases W with
  | nil => decide
  | cons b T => cases b <;> simp [defectRank] <;> omega
theorem dr_00 (W : List Bool) : defectRank W ≤ defectRank (false::false::W) := by
  have h := dr_zero_lower W
  change defectRank W ≤ 1+defectRank (false::W)
  omega

inductive ExitShape : Q → List Bool → Prop
  | a (W : List Bool) : ExitShape A (true::W)
  | b (W : List Bool) : ExitShape B (true::W)
  | c (W : List Bool) : ExitShape C (false::true::W)

def RankExit (v : Variant) (W : List Bool) : Prop :=
  (∃ n, ∀ R, run v n (lc B W R)=none) ∨
  (∃ n q U, RightExit v B W n q U ∧ ExitShape q U ∧ defectRank U≤defectRank W)

def RankScan (v : Variant) (q : Q) (U P : List Bool) (bound : Nat) : Prop :=
  (∃ n, ∀ R, run v n (rc q U (P++R))=none) ∨
  (∃ n p Z, ScanN v q U P n p Z ∧ ExitShape p Z ∧ defectRank Z≤bound)

def RankOracle (v : Variant) (r : Nat) : Prop :=
  ∀ W, defectRank W<r → RankExit v W

theorem rankScan_mono {v q U P b c} (h : RankScan v q U P b) (hb : b≤c) :
    RankScan v q U P c := by
  rcases h with h | ⟨n,p,Z,h,hs,hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨n,p,Z,h,hs,by omega⟩

theorem rankScan_exact (v : Variant) (q : Q) (U P : List Bool) (n : Nat) (p : Q) (Z : List Bool)
    (h : ScanN v q U P n p Z) (hs : ExitShape p Z) (b : Nat) (hb : defectRank Z≤b) :
    RankScan v q U P b := Or.inr ⟨n,p,Z,h,hs,hb⟩

theorem chain_none (v : Variant) {n m : Nat} {c d : Cfg}
    (h1 : run v n c=some d) (h2 : run v m d=none) : run v (n+m) c=none := by
  change iter (step v) (n+m) c=none
  rw [iter_add]
  change (run v n c).bind (run v m)=none
  rw [h1]
  exact h2

theorem rankScan_cat {v q U P b} (h : RankScan v q U P b) (S : List Bool) (c : Nat)
    (k : ∀ p Z, ExitShape p Z → defectRank Z≤b → RankScan v p Z S c) :
    RankScan v q U (P++S) c := by
  rcases h with ⟨n,h⟩ | ⟨n,p,Z,h,hs,hr⟩
  · exact Or.inl ⟨n,fun R => by simpa only [List.append_assoc] using h (S++R)⟩
  · rcases k p Z hs hr with ⟨m,hm⟩ | ⟨m,t,V,hm,ht,hv⟩
    · exact Or.inl ⟨n+m,fun R => by
        simpa only [List.append_assoc] using chain_none v (h (S++R)) (hm R)⟩
    · exact Or.inr ⟨n+m,t,V,ScanN.cat v h hm,ht,hv⟩

theorem rankScan_B0 (v : Variant) (r : Nat) (h : RankOracle v r) (W : List Bool)
    (hr : defectRank W<r) :
    RankScan v B (true::W) [false] (defectRank W) := by
  have hh := h (false::true::W) (by simpa using hr)
  rcases hh with ⟨n,hn⟩ | ⟨n,p,Z,hz,hs,hzrank⟩
  · exact Or.inl ⟨n,hn⟩
  · exact Or.inr ⟨n,p,Z,hz,hs,by simpa using hzrank⟩

theorem rankScan_0 (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U≤r) :
    RankScan v q U [false] (defectRank U+1) := by
  cases hs with
  | a W => exact rankScan_exact v A _ _ 1 B _ (by intro R; rfl) (.b _) _ (by simp; omega)
  | c W => exact rankScan_exact v C _ _ 1 A _ (by intro R; rfl) (.a _) _ (by simp; omega)
  | b W =>
    have hh := rankScan_B0 v r h W (by simp at hr; omega)
    exact rankScan_mono hh (by simp; omega)

theorem rankScan_pre {v q U P n p Z S b} (h : ScanN v q U P n p Z)
    (k : RankScan v p Z S b) : RankScan v q U (P++S) b := by
  rcases k with ⟨m,hm⟩ | ⟨m,t,V,hm,ht,hv⟩
  · exact Or.inl ⟨n+m,fun R => by
        simpa only [List.append_assoc] using chain_none v (h (S++R)) (hm R)⟩
  · exact Or.inr ⟨n+m,t,V,ScanN.cat v h hm,ht,hv⟩

theorem rankScan_00 (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U<r) :
    RankScan v q U [false,false] (defectRank U+2) := by
  cases hs with
  | a W =>
    have h1 : ScanN v A (true::W) [false] 1 B (true::true::W) := by intro R; rfl
    exact rankScan_mono (rankScan_pre h1 (rankScan_B0 v r h (true::W) hr)) (by omega)
  | b W =>
    have h1 := rankScan_B0 v r h W (by simp at hr; omega)
    apply rankScan_cat h1 [false]
    intro p Z hz hb
    exact rankScan_mono (rankScan_0 v r h p Z hz (by simp at hr; omega)) (by simp; omega)
  | c W =>
    exact rankScan_exact v C _ _ 2 B (true::true::false::true::W) (by intro R; rfl) (.b _) _ (by simp; omega)

theorem rankScan_C1_pre (v : Variant) (r : Nat) (h : RankOracle v r) (W P : List Bool)
    (hr : defectRank W<r) (b : Nat)
    (k : ∀ p Z, ExitShape p Z → defectRank Z≤defectRank W → RankScan v p Z (false::P) b) :
    RankScan v C W (true::P) b := by
  have hh := h W hr
  rcases hh with ⟨n,hn⟩ | ⟨n,p,Z,hz,hs,hrank⟩
  · exact Or.inl ⟨1+n,fun R => chain_none v (show run v 1 (rc C W ((true::P)++R)) =
      some (lc B W (false::(P++R))) by rfl) (hn _)⟩
  · have hh := k p Z hs hrank
    rcases hh with ⟨m,hm⟩ | ⟨m,t,V,hm,ht,hv⟩
    · exact Or.inl ⟨1+n+m,fun R => chain_none v (chain v
        (show run v 1 (rc C W ((true::P)++R))=some (lc B W (false::(P++R))) by rfl)
        (hz _)) (hm R)⟩
    · exact Or.inr ⟨1+n+m,t,V,fun R => chain v (chain v
        (show run v 1 (rc C W ((true::P)++R))=some (lc B W (false::(P++R))) by rfl)
        (hz _)) (hm R),ht,hv⟩

theorem rankScan_10 (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U<r) :
    RankScan v q U [true,false] (defectRank U+2) := by
  cases hs with
  | a W =>
    exact rankScan_exact v A _ _ 2 A (true::false::true::W) (by intro R; rfl) (.a _) _ (by simp)
  | b W =>
    have h1 : ScanN v B (true::W) [true] 3 B (true::false::W) := by intro R; rfl
    have hu := dr_zero_upper W
    exact rankScan_mono (rankScan_pre h1 (rankScan_B0 v r h (false::W) (by simp at hr; omega))) (by simp; omega)
  | c W =>
    apply rankScan_C1_pre v r h _ _ hr
    intro p Z hz hb
    exact rankScan_mono (rankScan_00 v r h p Z hz (by omega)) (by omega)

theorem rankScan_010 (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U≤r) :
    RankScan v q U [false,true,false] (defectRank U+1) := by
  cases hs with
  | a W =>
    have h1 : ScanN v A (true::W) [false,true] 4 B (true::false::true::W) := by intro R; rfl
    exact rankScan_mono (rankScan_pre h1 (rankScan_B0 v r h (false::true::W) (by simp at hr ⊢; omega))) (by simp; omega)
  | b W =>
    have h1 := rankScan_B0 v r h W (by simp at hr; omega)
    apply rankScan_cat h1 [true,false]
    intro p Z hz hb
    exact rankScan_mono (rankScan_10 v r h p Z hz (by simp at hr; omega)) (by simp; omega)
  | c W =>
    exact rankScan_exact v C _ _ 3 A (true::false::true::false::true::W)
      (by intro R; rfl) (.a _) _ (by simp; omega)

theorem rankScan_110 (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U<r) :
    RankScan v q U [true,true,false] (defectRank U+1) := by
  cases hs with
  | a W =>
    have h1 : ScanN v A (true::W) [true] 1 C (false::true::W) := by intro R; rfl
    apply rankScan_pre h1
    apply rankScan_C1_pre v r h _ _ (by simp at hr ⊢; omega)
    intro p Z hz hb
    exact rankScan_mono (rankScan_00 v r h p Z hz (by simp at hr hb; omega)) (by simp at hb ⊢; omega)
  | b W =>
    exact rankScan_exact v B _ _ 13 C (false::true::false::true::W)
      (by intro R; rfl) (.c _) _ (by simp; omega)
  | c W =>
    apply rankScan_C1_pre v r h _ _ hr
    intro p Z hz hb
    exact rankScan_mono (rankScan_010 v r h p Z hz (by omega)) (by omega)

theorem rankScan_1 (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U<r) :
    RankScan v q U [true] (defectRank U+1) := by
  cases hs with
  | a W => exact rankScan_exact v A _ _ 1 C (false::true::W) (by intro R; rfl) (.c _) _ (by simp; omega)
  | b W =>
    have hh := dr_zero_upper W
    exact rankScan_exact v B _ _ 3 B (true::false::W) (by intro R; rfl) (.b _) _ (by simp; omega)
  | c W =>
    apply rankScan_C1_pre v r h _ [] hr
    intro p Z hz hb
    exact rankScan_mono (rankScan_0 v r h p Z hz (by omega)) (by omega)

theorem rankScan_X (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U≤r) :
    RankScan v q U x (defectRank U) := by
  cases hs with
  | a W => exact rankScan_exact v A _ _ 4 B (true::false::true::W) (by intro R; rfl) (.b _) _ (by simp)
  | c W => exact rankScan_exact v C _ _ 2 C (false::true::false::true::W) (by intro R; rfl) (.c _) _ (by simp)
  | b W =>
    have h1 := rankScan_B0 v r h W (by simp at hr; omega)
    apply rankScan_cat h1 [true]
    intro p Z hz hb
    exact rankScan_mono (rankScan_1 v r h p Z hz (by simp at hr; omega)) (by simp; omega)

theorem rankScan_J (v : Variant) (r : Nat) (h : RankOracle v r) (q : Q) (U : List Bool)
    (hs : ExitShape q U) (hr : defectRank U<r) :
    RankScan v q U [false,false,true,true,false] (defectRank U+1) := by
  cases hs with
  | a W =>
    have h1 : ScanN v A (true::W) [false] 1 B (true::true::W) := by intro R; rfl
    apply rankScan_pre h1
    have h2 := rankScan_B0 v r h (true::W) hr
    apply rankScan_cat h2 [true,true,false]
    intro p Z hz hb
    exact rankScan_mono (rankScan_110 v r h p Z hz (by omega)) (by omega)
  | b W =>
    have h1 := rankScan_B0 v r h W (by simp at hr; omega)
    apply rankScan_cat h1 [false,true,true,false]
    intro p Z hz hb
    have h2 := rankScan_0 v r h p Z hz (by simp at hr; omega)
    apply rankScan_cat h2 [true,true,false]
    intro t V ht hv
    exact rankScan_mono (rankScan_110 v r h t V ht (by simp at hr; omega)) (by simp; omega)
  | c W =>
    exact rankScan_exact v C _ _ 15 C (false::true::false::true::true::false::true::W)
      (by intro R; rfl) (.c _) _ (by simp; omega)

theorem rankExit_exact (v : Variant) (W : List Bool) (n : Nat) (p : Q) (U : List Bool)
    (h : RightExit v B W n p U) (hs : ExitShape p U)
    (hr : defectRank U≤defectRank W) : RankExit v W := Or.inr ⟨n,p,U,h,hs,hr⟩

theorem rankExit_wrap (v : Variant) (W T P : List Bool) (k : Nat)
    (launch : ∀ R, run v k (lc B W R)=some (lc B T (P++R)))
    (inner : RankExit v T)
    (scan : ∀ q U, ExitShape q U → defectRank U≤defectRank T →
        RankScan v q U P (defectRank W)) :
    RankExit v W := by
  rcases inner with ⟨n,hn⟩ | ⟨n,q,U,hn,hs,hr⟩
  · exact Or.inl ⟨k+n,fun R => chain_none v (launch R) (hn _)⟩
  · rcases scan q U hs hr with ⟨m,hm⟩ | ⟨m,p,Z,hm,hz,hrz⟩
    · exact Or.inl ⟨k+n+m,fun R => chain_none v (chain v (launch R) (hn _)) (hm R)⟩
    · exact Or.inr ⟨k+n+m,p,Z,fun R => chain v (chain v (launch R) (hn _)) (hm R),hz,hrz⟩

theorem rankExit_X (v : Variant) (W : List Bool) (h : RankOracle v (defectRank W))
    (hi : RankExit v W) : RankExit v (x++W) := by
  apply rankExit_wrap v _ W x 2 (by intro R; rfl) hi
  intro q U hs hr
  exact rankScan_mono (rankScan_X v _ h q U hs hr) (by simpa using hr)

theorem rankExit_J (v : Variant) (W : List Bool) (h : RankOracle v (1+defectRank W)) :
    RankExit v (j++W) := by
  apply rankExit_wrap v _ W [false,false,true,true,false] 5 (by intro R; rfl) (h W (by omega))
  intro q U hs hr
  exact rankScan_mono (rankScan_J v _ h q U hs (by omega)) (by simp [j]; omega)

theorem rankExit_100 (v : Variant) (W : List Bool)
    (h : RankOracle v (defectRank (true::false::false::W))) :
    RankExit v (true::false::false::W) := by
  have hh := dr_00 W
  have hr : defectRank W < defectRank (true::false::false::W) := by simp; omega
  cases v with
  | RA =>
    exact rankExit_exact .RA _ 5 A (true::false::true::W) (by intro R; rfl) (.a _) (by simp; omega)
  | RD =>
    exact rankExit_exact .RD _ 5 B (true::false::true::W) (by intro R; rfl) (.b _) (by simp; omega)
  | LB =>
    apply rankExit_wrap .LB _ W [true,true,false] 3 (by intro R; rfl) (h W hr)
    intro q U hs hu
    exact rankScan_mono (rankScan_110 .LB _ h q U hs (by omega)) (by omega)

theorem rankExit_1 (v : Variant) : RankExit v [true] := by
  cases v with
  | RA => exact rankExit_exact .RA _ 5 A [true,false,true] (by intro R; rfl) (.a _) (by decide)
  | RD => exact rankExit_exact .RD _ 5 B [true,false,true] (by intro R; rfl) (.b _) (by decide)
  | LB => exact rankExit_exact .LB _ 17 A [true,false,true,false,true,false,true] (by intro R; rfl) (.a _) (by decide)

theorem rankExit_10 (v : Variant) : RankExit v [true,false] := by
  cases v with
  | RA => exact rankExit_exact .RA _ 5 A [true,false,true] (by intro R; rfl) (.a _) (by decide)
  | RD => exact rankExit_exact .RD _ 5 B [true,false,true] (by intro R; rfl) (.b _) (by decide)
  | LB => exact rankExit_exact .LB _ 17 A [true,false,true,false,true,false,true] (by intro R; rfl) (.a _) (by decide)

theorem rankExit_cases (v : Variant) (W : List Bool)
    (h : RankOracle v (defectRank W))
    (hshort : ∀ T, defectRank T=defectRank W → T.length<W.length → RankExit v T) :
    RankExit v W := by
  match W with
  | [] => exact rankExit_exact v _ 3 C x (by intro R; rfl) (.c _) (by decide)
  | [false] => exact rankExit_exact v _ 3 C x (by intro R; rfl) (.c _) (by decide)
  | [true] => exact rankExit_1 v
  | [true,false] => exact rankExit_10 v
  | [true,false,true] => exact rankExit_exact v _ 19 C jOut (by intro R; cases v <;> rfl) (.c _) (by decide)
  | [true,false,true,false] => exact rankExit_exact v _ 19 C jOut (by intro R; cases v <;> rfl) (.c _) (by decide)
  | false::false::T =>
    exact rankExit_exact v _ 3 C (x++T) (by intro R; rfl) (.c _) (by simpa using dr_00 T)
  | true::true::T =>
    have hh := dr_zero_upper T
    exact rankExit_exact v _ 3 B (true::false::T) (by intro R; rfl) (.b _) (by simp; omega)
  | true::false::false::T => exact rankExit_100 v T h
  | true::false::true::true::T =>
    exact Or.inl ⟨4,fun R => by cases v <;> rfl⟩
  | true::false::true::false::false::T =>
    exact rankExit_exact v _ 19 C (jOut++T) (by intro R; cases v <;> rfl) (.c _)
      (by have hh := dr_00 T; simp [jOut]; omega)
  | true::false::true::false::true::T => exact rankExit_J v T h
  | false::true::T => exact rankExit_X v T h (hshort T (by simp) (by simp; omega))

theorem rankExit_all (v : Variant) (W : List Bool) : RankExit v W := by
  suffices hh : ∀ r : Nat, ∀ T : List Bool, defectRank T=r → RankExit v T from hh _ W rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    suffices h : ∀ l : Nat, ∀ T : List Bool, defectRank T=r → T.length=l → RankExit v T from
      fun T hr => h _ T hr rfl
    intro l
    induction l using Nat.strongRecOn with
    | ind l il =>
      intro T hr hl
      apply rankExit_cases v T
      · intro Z hz
        exact ih (defectRank Z) (by omega) Z rfl
      · intro Z hz hlen
        exact il Z.length (by omega) Z (by omega) rfl

#print axioms rankExit_all
end BB6.Agent43.PairedGapSweep
