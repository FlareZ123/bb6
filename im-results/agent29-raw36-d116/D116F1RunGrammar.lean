import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116F1RunGrammar
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨false,false,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,4⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,0⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,0⟩)
  | 4, true => some (some ⟨true,false,1⟩)
  | 5, false => some (some ⟨true,false,3⟩)
  | 5, true => none
  | _, _ => none

abbrev O (n : Nat) := rep [true] n
abbrev A (n : Nat) := rep (w "10") n
abbrev Q (n : Nat) := rep (w "1010") n
abbrev P (n : Nat) := rep (w "1011") n
abbrev H (n : Nat) := rep (w "1110") n
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def root (R : List Bool) : Z0 := D (w "00110"++R) []
def frame (n j : Nat) (T : List Bool) : Z0 :=
  D (O n++T) (w "10"++(Q j++w "00"))
def bframe (m j : Nat) (L : List Bool) : Z0 :=
  B (false::L) (A m++(w "1110"++(Q j++w "00")))

def Reach (x y : Z0) : Prop := ∃ k, 0<k ∧ run0 table k x = some y

private theorem join {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,g⟩ := g
  exact ⟨k+l,by omega,join0 h g⟩

private theorem pad (q : Fin 6) (R : List Bool) (z : Z0) :
    Reach ⟨q,[false],R⟩ z → Reach ⟨q,[],R⟩ z := by
  rintro ⟨k,hk,h⟩
  cases k with
  | zero => omega
  | succ k => exact ⟨k+1,hk,h⟩

private theorem repAdd (W : List Bool) (n m : Nat) :
    rep W (n+m) = rep W n++rep W m := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [rep,ih,List.append_assoc]

private theorem repLen (W : List Bool) (n : Nat) : (rep W n).length = W.length*n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,ih,Nat.mul_succ,Nat.add_comm]

private theorem oLen (n : Nat) : (O n).length = n := by
  simp [repLen]

private theorem oPair (n : Nat) : O (2*n) = rep (w "11") n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change w "11"++O (2*n) = _
    rw [ih]
    rfl

private theorem aPair (n : Nat) : A (2*n) = Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change w "1010"++A (2*n) = _
    rw [ih]
    rfl

private theorem aOdd (n : Nat) : A (2*n+1) = Q n++w "10" := by
  change rep (w "10") (2*n+1) = _
  rw [repAdd]
  change A (2*n)++w "10" = _
  rw [aPair]

private theorem rotate (a b : List Bool) (n : Nat) :
    rep (a++b) n ++ a = a ++ rep (b++a) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

private theorem sweepB (m : Nat) (L R : List Bool) :
    run0 table (2*m) (B (rep (w "11") m++L) R) = some (B L (A m++R)) := by
  simpa only [B,List.nil_append] using
    sweepL table 1 [] [] (w "11") (w "10") 2
      (by intro L R; rfl) m L R

private theorem toB (m j : Nat) (T : List Bool) :
    run0 table (2+2*m) (frame (2*m+2) j T) =
      some (B T (A m++(w "1110"++(Q j++w "00")))) := by
  have h : run0 table 2 (frame (2*m+2) j T) =
      some (B (O (2*m)++T) (w "1110"++(Q j++w "00"))) := by rfl
  rw [oPair] at h
  exact join0 h (sweepB m T (w "1110"++(Q j++w "00")))

private theorem toBodd (m j : Nat) :
    run0 table (2+2*m+5) (frame (2*m+3) j []) =
      some (B [] (w "100"++(A m++(w "1110"++(Q j++w "00"))))) := by
  have h : run0 table 2 (frame (2*m+3) j []) =
      some (B (O (2*m+1)) (w "1110"++(Q j++w "00"))) := by
    simp only [frame,List.append_nil]
    rfl
  have hh : O (2*m+1) = rep (w "11") m++[true] := by
    change rep [true] (2*m+1) = _
    rw [repAdd]
    change O (2*m)++[true] = _
    rw [oPair]
  rw [hh] at h
  have hs := sweepB m [true] (w "1110"++(Q j++w "00"))
  have h5 : run0 table 5 (B [true] (A m++(w "1110"++(Q j++w "00")))) =
      some (B [] (w "100"++(A m++(w "1110"++(Q j++w "00"))))) := by rfl
  exact join0 (join0 h hs) h5

private theorem load (n : Nat) (L R : List Bool) :
    run0 table (8*n) (B (false::L) (Q n++R)) =
      some (B (false::(P n++L)) R) := by
  simpa only [B,List.cons_append,List.nil_append] using
    sweepR table 1 [false] [] (w "1010") (w "1011") 8
      (by intro L R; rfl) n L R

/-- All odd-count B sweeps terminate in a D root, with the original
    untouched left suffix still opaque. -/
theorem bOdd (u j : Nat) (L : List Bool) :
    Reach (bframe (2*u+1) j L) (root (H j++(O 4++(P u++L)))) := by
  have h1 := load u L (w "101110"++(Q j++w "00"))
  have h2 : run0 table 10 (B (false::(P u++L)) (w "101110"++(Q j++w "00"))) =
      some (B (false::(w "11"++(P u++L))) (Q (j+1)++w "00")) := by rfl
  have h3 := load (j+1) (w "11"++(P u++L)) (w "00")
  have h4 : run0 table 2 (B (false::(P (j+1)++(w "11"++(P u++L)))) (w "00")) =
      some (D (w "001"++(P (j+1)++(w "11"++(P u++L)))) []) := by rfl
  have hh : w "001"++(P (j+1)++(w "11"++(P u++L))) =
      w "00110"++(H j++(O 4++(P u++L))) := by
    have hr := rotate (w "11") (w "10") j
    change H j++w "11" = w "11"++P j at hr
    have hs := congrArg (fun x : List Bool => x++(w "11"++(P u++L))) hr
    simp only [List.append_assoc] at hs
    change w "00110"++(w "11"++(P j++(w "11"++(P u++L)))) = _
    rw [← hs]
    rfl
  rw [hh] at h4
  have hh1 : run0 table (8*u) (bframe (2*u+1) j L) =
      some (B (false::(P u++L)) (w "101110"++(Q j++w "00"))) := by
    unfold bframe
    rw [aOdd,List.append_assoc]
    exact h1
  exact ⟨_,by omega,join0 (join0 (join0 hh1 h2) h3) h4⟩

/-- Even B sweep carries into the next run. The j counter increases. -/
theorem bEven (u j : Nat) (L : List Bool) :
    Reach (bframe (2*(u+1)) j L)
      (D (w "111"++(P u++L)) (w "10"++(Q (j+1)++w "00"))) := by
  have h1 := load (u+1) L (w "1110"++(Q j++w "00"))
  have h2 : run0 table 4 (B (false::(P (u+1)++L)) (w "1110"++(Q j++w "00"))) =
      some (D (true::(P (u+1)++L)) (Q (j+1)++w "00")) := by rfl
  have h3 : run0 table 6 (D (true::(P (u+1)++L)) (Q (j+1)++w "00")) =
      some (D (w "111"++(P u++L)) (w "10"++(Q (j+1)++w "00"))) := by rfl
  unfold bframe
  rw [aPair]
  exact ⟨_,by omega,join0 (join0 h1 h2) h3⟩

/-- Non-minimal even sweep returns immediately through the odd m=1
    branch. The m=2 case is the genuine recursion on the left word. -/
theorem bBig (u j : Nat) (L : List Bool) :
    Reach (bframe (2*(u+2)) j L)
      (root (H (j+1)++(O 6++(P u++L)))) := by
  have h := bEven (u+1) j L
  have h' : Reach (bframe (2*(u+2)) j L)
      (frame 4 (j+1) (false::(w "11"++(P u++L)))) := h
  have hs := toB 1 (j+1) (false::(w "11"++(P u++L)))
  have hb : Reach (frame 4 (j+1) (false::(w "11"++(P u++L))))
      (bframe 1 (j+1) (w "11"++(P u++L))) := ⟨4,by decide,hs⟩
  have hodd := bOdd 0 (j+1) (w "11"++(P u++L))
  exact join (join h' hb) hodd

/-- All internal one-runs have odd length at least three; the last
    run is any positive length. No restriction on the number of runs. -/
inductive Shape : List Bool → Prop
  | last (a : Nat) (ha : 0<a) : Shape (O a)
  | add (a : Nat) (ha : 3≤a) (ho : a%2=1) {R : List Bool} (hr : Shape R) :
      Shape (O a++false::R)

def lenOK (R : List Bool) : Prop := R.length%4=3 ∨ R.length%4=0
def frameOK (n : Nat) (T : List Bool) : Prop :=
  (n+T.length)%4=0 ∨ (n+T.length)%4=1

private theorem oAdd (a b : Nat) : O (a+b)=O a++O b := repAdd _ a b

private theorem boost (c : Nat) (hc : 2≤c) (he : c%2=0) (L : List Bool)
    (hl : L=[] ∨ Shape L ∨ L=w "101") : Shape (O c++L) := by
  rcases hl with h | h | h
  · rw [h,List.append_nil]
    exact Shape.last c (by omega)
  · cases h with
    | last a ha =>
      rw [← oAdd]
      exact Shape.last (c+a) (by omega)
    | add a ha ho hr =>
      rw [← List.append_assoc,← oAdd]
      exact Shape.add (c+a) (by omega) (by omega) hr
  · rw [h]
    have hh : O c++w "101" = O (c+1)++false::O 1 := by
      rw [oAdd]
      simp only [List.append_assoc]
      rfl
    rw [hh]
    exact Shape.add (c+1) (by omega) (by omega) (Shape.last 1 (by decide))

private theorem packed (u c : Nat) (hc : 2≤c) (he : c%2=0) (L : List Bool)
    (hl : L=[] ∨ Shape L ∨ L=w "101") :
    Shape (O c++(P u++L)) := by
  induction u generalizing c with
  | zero => exact boost c hc he L hl
  | succ u ih =>
    have h := ih 2 (by decide) (by decide)
    have hh : O c++(P (u+1)++L) =
        O (c+1)++false::(O 2++(P u++L)) := by
      rw [oAdd]
      simp only [List.append_assoc]
      rfl
    rw [hh]
    exact Shape.add (c+1) (by omega) (by omega) h

private theorem shapePrefix (j : Nat) {L : List Bool} (hl : Shape L) :
    Shape (H j++L) := by
  induction j with
  | zero => exact hl
  | succ j ih =>
    exact Shape.add 3 (by decide) (by decide) ih

private theorem packLen (j c u : Nat) (L : List Bool) :
    (H j++(O c++(P u++L))).length=4*j+c+4*u+L.length := by
  simp only [List.length_append,repLen,List.length_cons,List.length_nil]
  omega

def ReturnGood (x : Z0) : Prop :=
  ∃ R, Shape R ∧ lenOK R ∧ Reach x (root R)

/-- An empty tail has no recursion. The two permitted residues imply
    that the B counter is odd, ruling out the exceptional m=0,2 cases. -/
theorem finish (n j : Nat) (hn : 4≤n) (hf : frameOK n []) :
    ReturnGood (frame n j []) := by
  unfold frameOK at hf
  simp only [List.length_nil,Nat.add_zero] at hf
  rcases hf with h0 | h1
  · let u := (n-4)/4
    have hu : n=2*(2*u+1)+2 := by dsimp [u]; omega
    rw [hu]
    have hb := toB (2*u+1) j []
    have hbo := bOdd u j []
    have hpad := pad 1 (A (2*u+1)++(w "1110"++(Q j++w "00")))
        (root (H j++(O 4++(P u++[])))) hbo
    refine ⟨_,shapePrefix j (packed u 4 (by decide) (by decide) [] (Or.inl rfl)),?_,?_⟩
    · unfold lenOK
      rw [packLen]
      simp only [List.length_nil,Nat.add_zero]
      omega
    · exact join ⟨_,by omega,hb⟩ hpad
  · let u := (n-5)/4
    have hu : n=2*(2*u+1)+3 := by dsimp [u]; omega
    rw [hu]
    have hb := toBodd (2*u+1) j
    have h3 : run0 table 3
        (B [] (w "100"++(A (2*u+1)++(w "1110"++(Q j++w "00"))))) =
        some (bframe (2*u+1) j (w "101")) := by rfl
    have hbo := bOdd u j (w "101")
    refine ⟨_,shapePrefix j (packed u 4 (by decide) (by decide) _ (Or.inr (Or.inr rfl))),?_,?_⟩
    · unfold lenOK
      rw [packLen]
      simp only [List.length_cons,List.length_nil]
      omega
    · exact join (join ⟨_,by omega,hb⟩ ⟨3,by decide,h3⟩) hbo

private theorem easy {L : List Bool} (hl : Shape L)
    (n j : Nat) (hn : 4≤n) (he : n%2=0) (hf : frameOK n (false::L))
    (h6 : n≠6) : ReturnGood (frame n j (false::L)) := by
  let m := (n-2)/2
  have hm : n=2*m+2 := by dsimp [m]; omega
  have hmb : 1≤m := by omega
  have hm2 : m≠2 := by omega
  have hb : Reach (frame n j (false::L)) (bframe m j L) := by
    rw [hm]
    exact ⟨_,by omega,toB m j (false::L)⟩
  unfold frameOK at hf
  simp only [List.length_cons] at hf
  by_cases ho : m%2=1
  · let u := m/2
    have hu : m=2*u+1 := by dsimp [u]; omega
    have hbo := bOdd u j L
    rw [hu] at hb
    refine ⟨_,shapePrefix j (packed u 4 (by decide) (by decide) L (Or.inr (Or.inl hl))),?_,join hb hbo⟩
    unfold lenOK
    rw [packLen]
    omega
  · let u := (m-4)/2
    have hu : m=2*(u+2) := by dsimp [u]; omega
    have hbo := bBig u j L
    rw [hu] at hb
    refine ⟨_,shapePrefix (j+1) (packed u 6 (by decide) (by decide) L (Or.inr (Or.inl hl))),?_,join hb hbo⟩
    unfold lenOK
    rw [packLen]
    omega

/-- Only n=6 requires recursion into the next run. This consumes one
    run and preserves the length residues (the left word shrinks by four). -/
theorem process {L : List Bool} (hl : Shape L)
    (n j : Nat) (hn : 4≤n) (he : n%2=0) (hf : frameOK n (false::L)) :
    ReturnGood (frame n j (false::L)) := by
  induction hl generalizing n j with
  | last a ha =>
    by_cases h6 : n=6
    · subst n
      have hb : Reach (frame 6 j (false::O a)) (bframe 2 j (O a)) :=
        ⟨6,by decide,toB 2 j (false::O a)⟩
      have hc : Reach (bframe 2 j (O a)) (frame (a+3) (j+1) []) := by
        have h := bEven 0 j (O a)
        unfold frame
        rw [List.append_nil]
        exact h
      have hf' : frameOK (a+3) [] := by
        unfold frameOK at *
        simp only [List.length_cons,List.length_nil,Nat.add_zero,oLen] at *
        omega
      obtain ⟨R,hs,hr,hreach⟩ := finish (a+3) (j+1) (by omega) hf'
      exact ⟨R,hs,hr,join (join hb hc) hreach⟩
    · exact easy (Shape.last a ha) n j hn he hf h6
  | @add a ha ho L hl ih =>
    by_cases h6 : n=6
    · subst n
      have hb : Reach (frame 6 j (false::(O a++false::L)))
          (bframe 2 j (O a++false::L)) :=
        ⟨6,by decide,toB 2 j (false::(O a++false::L))⟩
      have hc : Reach (bframe 2 j (O a++false::L)) (frame (a+3) (j+1) (false::L)) := by
        have h := bEven 0 j (O a++false::L)
        exact h
      have hf' : frameOK (a+3) (false::L) := by
        unfold frameOK at *
        simp only [List.length_cons,List.length_append,oLen] at *
        omega
      obtain ⟨R,hs,hr,hreach⟩ := ih (a+3) (j+1) (by omega) (by omega) hf'
      exact ⟨R,hs,hr,join (join hb hc) hreach⟩
    · exact easy (Shape.add a ha ho hl) n j hn he hf h6

/-- The blank-reachable D-root language is closed under positive-time
    primitive execution, not just under a finite set of observed returns. -/
theorem progress {R : List Bool} (hs : Shape R) (hl : lenOK R) :
    ReturnGood (root R) := by
  cases hs with
  | last a ha =>
    have hh : 3≤a := by
      unfold lenOK at hl
      rw [oLen] at hl
      omega
    have h8 : Reach (root (O a)) (frame (a+1) 0 []) :=
      ⟨8,by decide,by simp only [frame,List.append_nil]; rfl⟩
    have hf : frameOK (a+1) [] := by
      unfold frameOK lenOK at *
      simp only [List.length_nil,Nat.add_zero,oLen] at *
      omega
    obtain ⟨R,hs,hr,hreach⟩ := finish (a+1) 0 (by omega) hf
    exact ⟨R,hs,hr,join h8 hreach⟩
  | @add a ha ho L hs =>
    have h8 : Reach (root (O a++false::L)) (frame (a+1) 0 (false::L)) :=
      ⟨8,by decide,by rfl⟩
    have hf : frameOK (a+1) (false::L) := by
      unfold frameOK lenOK at *
      simp only [List.length_cons,List.length_append,oLen] at *
      omega
    obtain ⟨R,hs,hr,hreach⟩ := process hs (a+1) 0 (by omega) (by omega) hf
    exact ⟨R,hs,hr,join h8 hreach⟩

private theorem entry : run0 table 31 ⟨0,[],[]⟩ = some (root (O 3)) := by rfl

theorem arbitrary (k : Nat) : ∃ t R, k≤t ∧ Shape R ∧ lenOK R ∧
    run0 table t ⟨0,[],[]⟩ = some (root R) := by
  induction k with
  | zero => exact ⟨31,O 3,by omega,Shape.last 3 (by decide),Or.inl rfl,entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hs,hl,hr⟩ := ih
    obtain ⟨R',hs',hl',j,hj,hg⟩ := progress hs hl
    exact ⟨t+j,R',by omega,hs',hl',join0 hr hg⟩

open BB6Coverage.Agent50Zipper in
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hs,hl,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (root R) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl


#print axioms bOdd
#print axioms bEven
#print axioms process
#print axioms progress
#print axioms arbitrary
#print axioms never
end BB6.Agent7D116F1RunGrammar
