import D116A1RunTokens
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116F0Epoch
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7D116A1RunTokens

def table2 : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,1⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,1⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,3⟩)
  | 4, true => some (some ⟨false,false,0⟩)
  | 5, false => none
  | 5, true => some (some ⟨true,true,0⟩)
  | _, _ => none

def Path (b : Nat) (x y : Z0) : Prop :=
  ∃ k z, b ≤ k ∧ run0 table2 k x = some z ∧ Eq0 z y

theorem path0 (x : Z0) : Path 0 x x := ⟨0,x,by omega,rfl,eq_refl x⟩

theorem path_join {b c : Nat} {x y z : Z0} (h : Path b x y) (g : Path c y z) :
    Path (b+c) x z := by
  obtain ⟨k,v,hk,hr,he⟩ := h
  obtain ⟨j,u,hj,hs,hf⟩ := g
  obtain ⟨u',hs',he'⟩ := run_eq table2 j (eq_symm he) hs
  exact ⟨k+j,u',by omega,join0 hr hs',eq_trans (eq_symm he') hf⟩

theorem path_congr {b : Nat} {x y x' y' : Z0} (hx : Eq0 x x') (hy : Eq0 y y') :
    Path b x y → Path b x' y' := by
  rintro ⟨k,z,hk,hr,he⟩
  obtain ⟨z',hr',he'⟩ := run_eq table2 k hx hr
  exact ⟨k,z',hk,hr',eq_trans (eq_symm he') (eq_trans he hy)⟩

def Aroot (n : Nat) (W : List Bool) : Z0 := ⟨0,[],false::(rep [true] n++W)⟩
def P (n : Nat) (L R : List Bool) : Z0 := ⟨0,w "01"++rep [false] n++L,R⟩
def Q (n : Nat) (L R : List Bool) : Z0 := ⟨0,[true]++rep [false] n++L,R⟩
abbrev xB : List Bool := w "00111111"
abbrev yB : List Bool := w "000111111"
abbrev uB : List Bool := w "001111"
abbrev vB : List Bool := w "00000111111"
abbrev eB : List Bool := w "001111111111111"
abbrev lB : List Bool := w "00000000000111111"
abbrev jB : List Bool := w "0000000111111"
abbrev iB : List Bool := w "000000000111111"
abbrev cB : List Bool := w "0000111111"
abbrev dB : List Bool := w "000000111111"
abbrev gB : List Bool := w "0001111"
abbrev hB : List Bool := w "00001111"
abbrev fB : List Bool := w "000001111111111111"
abbrev kB : List Bool := w "0000000000111111"
abbrev rX : List Bool := w "01111110"
abbrev rY : List Bool := w "001111110"
abbrev rU : List Bool := w "011110"
abbrev rV : List Bool := w "00001111110"
abbrev rE : List Bool := w "011111111111110"
abbrev t5 : List Bool := w "11100000"
abbrev t7 : List Bool := w "1110000000"
abbrev t9 : List Bool := w "111000000000"
abbrev t12 : List Bool := w "111000000000000"
abbrev t13 : List Bool := w "1110000000000000"
abbrev s5 : List Bool := w "1010000"
abbrev s25 : List Bool := w "101010000"
abbrev bot : List Bool := w "11"

theorem root0 (R : List Bool) : Path 0 (Aroot 1 (lB++R)) (Aroot 3 (kB++R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root1 (R : List Bool) : Path 0 (Aroot 3 (kB++R)) (Aroot 7 (jB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem root2 (R : List Bool) : Path 0 (Aroot 7 (jB++R)) (Aroot 1 (cB++cB++R)) :=
  ⟨45,_,by omega,rfl,eq_refl _⟩

theorem root3 (R : List Bool) : Path 0 (Aroot 1 (cB++R)) (Aroot 3 (yB++R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root4 (R : List Bool) : Path 0 (Aroot 3 (yB++cB++R)) (Aroot 5 (fB++R)) :=
  ⟨67,_,by omega,rfl,eq_refl _⟩

theorem root5 (R : List Bool) : Path 0 (Aroot 5 (fB++R)) (Aroot 1 (xB++eB++R)) :=
  ⟨37,_,by omega,rfl,eq_refl _⟩

theorem root6 (R : List Bool) : Path 0 (Aroot 1 (xB++eB++R)) (Aroot 10 (eB++R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root7 (R : List Bool) : Path 0 (Aroot 1 (jB++R)) (Aroot 3 (dB++R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root8 (R : List Bool) : Path 0 (Aroot 3 (dB++R)) (Aroot 7 (yB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem root9 (R : List Bool) : Path 0 (Aroot 7 (yB++iB++R)) (Aroot 1 (hB++vB++dB++R)) :=
  ⟨83,_,by omega,rfl,eq_refl _⟩

theorem root10 (R : List Bool) : Path 0 (Aroot 1 (hB++R)) (Aroot 3 (gB++R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root11 (R : List Bool) : Path 0 (Aroot 3 (gB++vB++R)) (Aroot 5 (yB++xB++R)) :=
  ⟨59,_,by omega,rfl,eq_refl _⟩

theorem root12 (R : List Bool) : Path 0 (Aroot 5 (yB++xB++dB++R)) (Aroot 1 (uB++vB++xB++yB++R)) :=
  ⟨109,_,by omega,rfl,eq_refl _⟩

theorem root13 (R : List Bool) : Path 0 (Aroot 1 (uB++R)) (Aroot 8 (R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root14 (R : List Bool) : Path 0 (Aroot 8 (vB++R)) (Aroot 1 (vB++xB++R)) :=
  ⟨49,_,by omega,rfl,eq_refl _⟩

theorem root15 (R : List Bool) : Path 0 (Aroot 1 (vB++R)) (Aroot 3 (cB++R)) :=
  ⟨11,_,by omega,rfl,eq_refl _⟩

theorem root16 (R : List Bool) : Path 0 (Aroot 3 (cB++R)) (Aroot 14 (R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem entryF (R : List Bool) : Path 1 (Aroot 14 (false::(rX++rX++R))) (P 5 (t5++t13++bot) R) :=
  ⟨66,_,by omega,rfl,eq_refl _⟩

theorem entryE (R : List Bool) : Path 1 (Aroot 10 (false::(rE++rX++R))) (P 5 (t12++t9++bot) R) :=
  ⟨75,_,by omega,rfl,eq_refl _⟩

theorem pushX (L R : List Bool) : Path 0 (P 5 L (rX++R)) (P 5 (t5++L) R) :=
  ⟨14,_,by omega,rfl,eq_refl _⟩

theorem pushYX (L R : List Bool) : Path 0 (P 5 L (rY++rX++R)) (P 5 (t7++s5++L) R) :=
  ⟨43,_,by omega,rfl,eq_refl _⟩

theorem pushUV (L R : List Bool) : Path 0 (P 5 L (rU++rV++R)) (P 5 (t5++s25++L) R) :=
  ⟨65,_,by omega,rfl,eq_refl _⟩

theorem turn (L : List Bool) : Path 0 (P 5 (t5++L) []) (Q 5 L (w "01"++yB++w "00")) :=
  ⟨27,_,by omega,rfl,eq_refl _⟩

theorem pop5 (L R : List Bool) : Path 0 (Q 5 (t5++L) (w "01"++yB++R)) (Q 5 L (w "01"++yB++xB++R)) :=
  ⟨20,_,by omega,rfl,eq_refl _⟩

theorem pop7 (L R : List Bool) : Path 0 (Q 5 (t7++L) (w "01"++yB++R)) (Q 7 L (w "01"++yB++xB++R)) :=
  ⟨20,_,by omega,rfl,eq_refl _⟩

theorem pop13 (L R : List Bool) : Path 0 (Q 5 (t13++L) (w "01"++yB++R)) (Q 13 L (w "01"++yB++xB++R)) :=
  ⟨20,_,by omega,rfl,eq_refl _⟩

theorem fFirst7 (L R : List Bool) : Path 0 (Q 7 (s5++t7++L) (w "01"++yB++R)) (Q 7 L (w "01"++gB++vB++xB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem fFirst5 (L R : List Bool) : Path 0 (Q 7 (s5++t5++L) (w "01"++yB++R)) (Q 5 L (w "01"++gB++vB++xB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem fMore7 (L R : List Bool) : Path 0 (Q 7 (s5++t7++L) (w "01"++gB++vB++R)) (Q 7 L (w "01"++gB++vB++uB++vB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem fMore5 (L R : List Bool) : Path 0 (Q 7 (s5++t5++L) (w "01"++gB++vB++R)) (Q 5 L (w "01"++gB++vB++uB++vB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem fEnd (L R : List Bool) : Path 0 (Q 5 (t13++L) (w "01"++gB++vB++R)) (Q 13 L (w "01"++yB++uB++vB++R)) :=
  ⟨20,_,by omega,rfl,eq_refl _⟩

theorem eFirst5 (L R : List Bool) : Path 0 (Q 5 (s25++t5++L) (w "01"++yB++R)) (Q 5 L (w "01"++yB++yB++xB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem eFirst12 (L R : List Bool) : Path 0 (Q 5 (s25++t12++L) (w "01"++yB++R)) (Q 12 L (w "01"++yB++yB++xB++R)) :=
  ⟨29,_,by omega,rfl,eq_refl _⟩

theorem ePop12 (L R : List Bool) : Path 0 (Q 5 (t12++L) (w "01"++yB++R)) (Q 12 L (w "01"++yB++xB++R)) :=
  ⟨20,_,by omega,rfl,eq_refl _⟩

theorem ePop9 (L R : List Bool) : Path 0 (Q 12 (t9++L) (w "01"++yB++R)) (Q 9 L (w "01"++kB++xB++R)) :=
  ⟨27,_,by omega,rfl,eq_refl _⟩

theorem fExit (R : List Bool) : Path 0 (Q 13 bot (w "01"++yB++R)) (Aroot 1 (lB++xB++R)) :=
  ⟨28,_,by omega,rfl,eq_refl _⟩

theorem eExit (R : List Bool) : Path 0 (Q 9 bot (w "01"++kB++R)) (Aroot 1 (jB++iB++R)) :=
  ⟨24,_,by omega,rfl,eq_refl _⟩

theorem scan (A B : List Bool)
    (one : ∀ L R, Path 0 (P 5 L (A++R)) (P 5 (B++L) R))
    (n : Nat) (L R : List Bool) :
    Path 0 (P 5 L (rep A n++R)) (P 5 (rep B n++L) R) := by
  induction n generalizing L with
  | zero => exact path0 _
  | succ n ih =>
    have h := path_join (one L (rep A n++R)) (ih (B++L))
    rw [← List.append_assoc (rep B n) B L, rep_snoc B n] at h
    simpa only [rep,List.append_assoc] using h

theorem pop (n : Nat) (L R : List Bool) :
    Path 0 (Q 5 (rep t5 n++L) (w "01"++yB++R))
      (Q 5 L (w "01"++yB++rep xB n++R)) := by
  induction n generalizing R with
  | zero => exact path0 _
  | succ n ih =>
    have h := path_join (pop5 (rep t5 n++L) R) (ih (xB++R))
    simp only [List.append_assoc] at h
    rw [← List.append_assoc (rep xB n) xB R, rep_snoc xB n] at h
    simpa only [rep,List.append_assoc] using h

theorem rotateRep (A B : List Bool) (h : false::B = A++[false])
    (n : Nat) (R : List Bool) :
    false::(rep B n++R) = rep A n++false::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      false::(rep B (n+1)++R) = (false::B)++(rep B n++R) := by simp only [rep,List.append_assoc]; rfl
      _ = A++(false::(rep B n++R)) := by rw [h]; simp only [List.append_assoc]; rfl
      _ = rep A (n+1)++false::R := by rw [ih]; simp only [rep,List.append_assoc]

theorem rootPad (n : Nat) (R : List Bool) (k : Nat) :
    Eq0 (Aroot n (R++rep [false] k)) (Aroot n R) := by
  refine ⟨rfl,ray_refl _,?_⟩
  apply ray_cons
  simpa only [List.append_assoc] using ray_pad (rep [true] n++R) k

-- A complete forward and backward scan of the X tail, with an arbitrary left stack.
theorem xTail (n : Nat) (L : List Bool) :
    Path 0 (P 5 L (rep rX (n+1)))
      (Q 5 L (w "01"++yB++rep xB n++w "00")) := by
  have h := scan rX t5 pushX (n+1) L []
  have h1 : Path 0 (P 5 L (rep rX (n+1))) (P 5 (t5++rep t5 n++L) []) := by
    simpa only [List.append_nil,rep,List.append_assoc] using h
  have h2 := turn (rep t5 n++L)
  exact path_join (path_join h1 h2) (pop n L (w "00"))

-- Repeated reverse YX-pair frames after the first frame has been popped.
theorem fMore (n : Nat) (L R : List Bool) :
    Path 0 (Q 7 (rep (s5++t7) n++L) (w "01"++gB++vB++R))
      (Q 7 L (w "01"++gB++vB++rep (uB++vB) n++R)) := by
  induction n generalizing R with
  | zero => exact path0 _
  | succ n ih =>
    have h := path_join (fMore7 (rep (s5++t7) n++L) R) (ih (uB++vB++R))
    have hh : rep (uB++vB) n++(uB++vB++R) = (uB++vB)++rep (uB++vB) n++R := by
      rw [← List.append_assoc (rep (uB++vB) n) (uB++vB) R, rep_snoc]
    simp only [List.append_assoc] at h
    have hh' : rep (uB++vB) n++(uB++(vB++R)) = uB++(vB++(rep (uB++vB) n++R)) := by
      simpa only [List.append_assoc] using hh
    rw [hh'] at h
    simpa only [rep,List.append_assoc] using h

theorem eMore (n : Nat) (L R : List Bool) :
    Path 0 (Q 5 (rep (s25++t5) n++L) (w "01"++yB++R))
      (Q 5 L (w "01"++yB++rep (yB++xB) n++R)) := by
  induction n generalizing R with
  | zero => exact path0 _
  | succ n ih =>
    have h := path_join (eFirst5 (rep (s25++t5) n++L) R) (ih (yB++xB++R))
    have hh : rep (yB++xB) n++(yB++xB++R) = (yB++xB)++rep (yB++xB) n++R := by
      rw [← List.append_assoc (rep (yB++xB) n) (yB++xB) R, rep_snoc]
    simp only [List.append_assoc] at h
    have hh' : rep (yB++xB) n++(yB++(xB++R)) = yB++(xB++(rep (yB++xB) n++R)) := by
      simpa only [List.append_assoc] using hh
    rw [hh'] at h
    simpa only [rep,List.append_assoc] using h

theorem pairRotate (A B : List Bool) (n : Nat) :
    rep (A++B) n++A = A++rep (B++A) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]

theorem pairExpand (A B : List Bool) (n : Nat) (R : List Bool) :
    rep (A++B) (n+1)++R = A++rep (B++A) n++B++R := by
  have hh : rep (A++B) n++(A++B) = rep (A++B) (n+1) := by
    rw [rep_snoc]
    rfl
  rw [← hh, ← List.append_assoc (rep (A++B) n) A B, pairRotate]

theorem fUnwind (n : Nat) (R : List Bool) :
    Path 0 (Q 5 (rep (t7++s5) n++t5++t13++bot) (w "01"++yB++R))
      (Q 13 bot (w "01"++yB++rep (uB++vB) n++xB++xB++R)) := by
  cases n with
  | zero =>
    simpa only [rep,List.nil_append,List.append_assoc] using
      path_join (pop5 (t13++bot) R) (pop13 bot (xB++R))
  | succ n =>
    have h1 := pop7 (rep (s5++t7) n++s5++t5++t13++bot) R
    have h1' : Path 0 (Q 5 (rep (t7++s5) (n+1)++t5++t13++bot) (w "01"++yB++R))
       (Q 7 (rep (s5++t7) n++s5++t5++t13++bot) (w "01"++yB++xB++R)) := by
      have he := pairExpand t7 s5 n (t5++t13++bot)
      simp only [List.append_assoc] at he ⊢ h1
      rw [he]
      exact h1
    cases n with
    | zero =>
      have h2 := fFirst5 (t13++bot) (xB++R)
      have h3 := fEnd bot (xB++xB++R)
      have h := path_join (path_join h1' h2) h3
      simpa only [rep,List.append_assoc,List.append_nil] using h
    | succ n =>
      have h2 := fFirst7 (rep (s5++t7) n++s5++t5++t13++bot) (xB++R)
      have h3 := fMore n (s5++t5++t13++bot) (xB++xB++R)
      have h4 := fMore5 (t13++bot) (rep (uB++vB) n++xB++xB++R)
      have h5 := fEnd bot (uB++vB++rep (uB++vB) n++xB++xB++R)
      simp only [List.append_assoc] at h1' h2 h3 h4 h5
      have h := path_join (path_join (path_join (path_join h1' h2) h3) h4) h5
      simpa only [rep,List.append_assoc] using h

theorem eUnwind (n : Nat) (R : List Bool) :
    Path 0 (Q 5 (rep (t5++s25) n++t12++t9++bot) (w "01"++yB++R))
      (Q 9 bot (w "01"++kB++xB++rep (yB++xB) n++xB++R)) := by
  cases n with
  | zero =>
    simpa only [rep,List.nil_append,List.append_assoc] using
      path_join (ePop12 (t9++bot) R) (ePop9 bot (xB++R))
  | succ n =>
    have h1 := pop5 (rep (s25++t5) n++s25++t12++t9++bot) R
    have h1' : Path 0 (Q 5 (rep (t5++s25) (n+1)++t12++t9++bot) (w "01"++yB++R))
       (Q 5 (rep (s25++t5) n++s25++t12++t9++bot) (w "01"++yB++xB++R)) := by
      have he := pairExpand t5 s25 n (t12++t9++bot)
      simp only [List.append_assoc] at he ⊢ h1
      rw [he]
      exact h1
    have h2 := eMore n (s25++t12++t9++bot) (xB++R)
    have h3 := eFirst12 (t9++bot) (rep (yB++xB) n++xB++R)
    have h4 := ePop9 bot (yB++xB++rep (yB++xB) n++xB++R)
    simp only [List.append_assoc] at h1' h2 h3 h4
    have h := path_join (path_join (path_join h1' h2) h3) h4
    simpa only [rep,List.append_assoc] using h

-- F-phase converts (YX)^n into (UV)^n, adding one X at the right boundary.
theorem fLong (n m : Nat) :
    Path 1 (Aroot 14 (xB++xB++rep (yB++xB) n++rep xB (m+1)))
      (Aroot 1 (lB++xB++rep (uB++vB) n++xB++xB++rep xB m)) := by
  have h1 := entryF (rep (rY++rX) n++rep rX (m+1))
  have h2 := scan (rY++rX) (t7++s5)
    (by intro L R; simpa only [List.append_assoc] using pushYX L R)
    n (t5++t13++bot) (rep rX (m+1))
  have h3 := xTail m (rep (t7++s5) n++t5++t13++bot)
  have h4 := fUnwind n (rep xB m++w "00")
  have h5 := fExit (rep (uB++vB) n++xB++xB++rep xB m++w "00")
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := path_join (path_join (path_join (path_join h1 h2) h3) h4) h5
  have hr1 := rotateRep (yB++xB) (rY++rX) (by rfl) n (rep rX (m+1))
  have hr2 := rotateRep xB rX (by rfl) (m+1) []
  have hr3 : false::(rX++(rX++(rep (rY++rX) n++rep rX (m+1)))) =
      xB++xB++rep (yB++xB) n++rep xB (m+1)++[false] := by
    change xB++xB++false::(rep (rY++rX) n++rep rX (m+1)) = _
    rw [hr1]
    have hh : false::rep rX (m+1) = rep xB (m+1)++[false] := by
      simpa only [List.append_nil] using hr2
    rw [hh]
    simp only [List.append_assoc]
  rw [hr3] at h
  have hh : Path 1
      (Aroot 14 ((xB++xB++rep (yB++xB) n++rep xB (m+1))++[false]))
      (Aroot 1 ((lB++xB++rep (uB++vB) n++xB++xB++rep xB m)++w "00")) := by
    simpa only [List.append_assoc] using h
  exact path_congr (rootPad 14 _ 1) (rootPad 1 _ 2) hh

-- E-phase reverses that encoding and produces the second boundary pair.
theorem eLong (n m : Nat) :
    Path 1 (Aroot 10 (eB++xB++rep (uB++vB) n++rep xB (m+1)))
      (Aroot 1 (jB++iB++xB++rep (yB++xB) n++xB++rep xB m)) := by
  have h1 := entryE (rep (rU++rV) n++rep rX (m+1))
  have h2 := scan (rU++rV) (t5++s25)
    (by intro L R; simpa only [List.append_assoc] using pushUV L R)
    n (t12++t9++bot) (rep rX (m+1))
  have h3 := xTail m (rep (t5++s25) n++t12++t9++bot)
  have h4 := eUnwind n (rep xB m++w "00")
  have h5 := eExit (xB++rep (yB++xB) n++xB++rep xB m++w "00")
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := path_join (path_join (path_join (path_join h1 h2) h3) h4) h5
  have hr1 := rotateRep (uB++vB) (rU++rV) (by rfl) n (rep rX (m+1))
  have hr2 := rotateRep xB rX (by rfl) (m+1) []
  have hr3 : false::(rE++(rX++(rep (rU++rV) n++rep rX (m+1)))) =
      eB++xB++rep (uB++vB) n++rep xB (m+1)++[false] := by
    change eB++xB++false::(rep (rU++rV) n++rep rX (m+1)) = _
    rw [hr1]
    have hh : false::rep rX (m+1) = rep xB (m+1)++[false] := by
      simpa only [List.append_nil] using hr2
    rw [hh]
    simp only [List.append_assoc]
  rw [hr3] at h
  have hh : Path 1
      (Aroot 10 ((eB++xB++rep (uB++vB) n++rep xB (m+1))++[false]))
      (Aroot 1 ((jB++iB++xB++rep (yB++xB) n++xB++rep xB m)++w "00")) := by
    simpa only [List.append_assoc] using h
  exact path_congr (rootPad 10 _ 1) (rootPad 1 _ 2) hh

theorem shortF (R : List Bool) :
    Path 0 (Aroot 1 (lB++R)) (Aroot 10 (eB++R)) := by
  have h0 := root0 R
  have h1 := root1 R
  have h2 := root2 R
  have h3 := root3 (cB++R)
  have h4 := root4 R
  have h5 := root5 R
  have h6 := root6 R
  simp only [List.append_assoc] at h0 h1 h2 h3 h4 h5 h6
  exact path_join (path_join (path_join (path_join (path_join (path_join h0 h1) h2) h3) h4) h5) h6

theorem shortE (R : List Bool) :
    Path 0 (Aroot 1 (jB++iB++R)) (Aroot 14 (xB++xB++yB++R)) := by
  have h7 := root7 (iB++R)
  have h8 := root8 (iB++R)
  have h9 := root9 R
  have h10 := root10 (vB++dB++R)
  have h11 := root11 (dB++R)
  have h12 := root12 R
  have h13 := root13 (vB++xB++yB++R)
  have h14 := root14 (xB++yB++R)
  have h15 := root15 (xB++xB++yB++R)
  have h16 := root16 (xB++xB++yB++R)
  simp only [List.append_assoc] at h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have h := path_join (path_join (path_join (path_join (path_join (path_join (path_join (path_join (path_join h7 h8) h9) h10) h11) h12) h13) h14) h15) h16
  simpa only [List.append_assoc] using h

def family (n : Nat) : Z0 :=
  Aroot 14 (xB++xB++rep (yB++xB) n++rep xB (n+1))

theorem epoch (n : Nat) : Path 1 (family n) (family (n+1)) := by
  have h1 := fLong n n
  have h2 := shortF (xB++rep (uB++vB) n++xB++xB++rep xB n)
  have h3 := eLong n (n+1)
  have h4 := shortE (xB++rep (yB++xB) n++xB++rep xB (n+1))
  simp only [rep,List.append_assoc] at h1 h2 h3 h4
  have h := path_join (path_join (path_join h1 h2) h3) h4
  obtain ⟨k,z,hk,hr,he⟩ := h
  exact ⟨k,z,by omega,by simpa only [family,rep,List.append_assoc] using hr,
     by simpa only [family,rep,List.append_assoc] using he⟩

theorem seed2 : Path 0 ⟨0,[],[]⟩ (family 0) := by
  have h : run0 table2 779 ⟨0,[],[]⟩ =
      some (Aroot 14 (xB++xB++xB++w "00")) := rfl
  exact ⟨779,_,by omega,h,rootPad 14 (xB++xB++xB) 2⟩

theorem live (n : Nat) : Path n ⟨0,[],[]⟩ (family n) := by
  induction n with
  | zero => exact seed2
  | succ n ih => exact path_join ih (epoch n)

/-- Every completion of the exact F0-hole table is nonhalting on the blank tape. -/
theorem never (m : Machine) (hm : compatible table2 m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table2 t start).map project = some z :=
    (run_project table2 t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table2 t start with
  | none => simp [h] at hz
  | some zz =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table2 m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

/-- Exact literal alias consumed by the D116 manual certificate bank. -/
abbrev table : PartialMachine := table2

#print axioms live
#print axioms never
end BB6.Agent7D116F0Epoch
