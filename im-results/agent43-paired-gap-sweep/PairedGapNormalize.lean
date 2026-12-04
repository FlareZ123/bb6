import PairedGapCore
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

theorem LeftPath.cat {q p t : Q} {L R W T : List Bool} {n m : Nat}
    (h : LeftPath q p L R n) (hs : LeftPath p t W T m) :
    LeftPath q t (L++W) (T++R) (n+m) := by
  induction h with
  | nil => simpa using hs
  | bx h ih => simpa only [List.append_assoc,Nat.add_assoc] using LeftPath.bx ih
  | byEdge h ih => simpa only [List.append_assoc,Nat.add_assoc] using LeftPath.byEdge ih
  | dx h ih => simpa only [List.append_assoc,Nat.add_assoc] using LeftPath.dx ih
  | fx h ih => simpa only [List.append_assoc,Nat.add_assoc] using LeftPath.fx ih
  | fy h ih => simpa only [List.append_assoc,Nat.add_assoc] using LeftPath.fy ih

theorem path_alts_B (k : Nat) :
    LeftPath B B (xs k) (xs k) (2*k) := by
  induction k with
  | zero => exact LeftPath.nil B
  | succ k ih =>
    have h := LeftPath.bx ih
    rw [xs_snoc] at h
    rw [show 2+2*k=2*(k+1) by omega] at h
    exact h

theorem path_gap_D (g : Nat) :
    ∃ R n, LeftPath D D (gap g) R n := by
  cases g with
  | zero =>
    exact ⟨_,_,LeftPath.dx (LeftPath.fy (LeftPath.nil D))⟩
  | succ g =>
    have h := (path_alts_B g).cat (LeftPath.byEdge (LeftPath.nil D))
    have h' := LeftPath.dx (LeftPath.fx h)
    exact ⟨_,_,h'⟩

theorem path_tail_D (b : Nat) :
    ∃ p R n, LeftPath D p (xs b) R n := by
  cases b with
  | zero => exact ⟨D,[],0,LeftPath.nil D⟩
  | succ b =>
    cases b with
    | zero => exact ⟨F,_,_,LeftPath.dx (LeftPath.nil F)⟩
    | succ b => exact ⟨B,_,_,LeftPath.dx (LeftPath.fx (path_alts_B b))⟩

theorem path_gaps_D (gs : List Nat) (b : Nat) :
    ∃ p R n, LeftPath D p (gaps gs++xs b) R n := by
  induction gs with
  | nil => exact path_tail_D b
  | cons g gs ih =>
    obtain ⟨R,n,h⟩ := path_gap_D g
    obtain ⟨p,T,m,ht⟩ := ih
    exact ⟨p,T++R,n+m,by simpa only [gaps,List.append_assoc] using h.cat ht⟩

theorem sepBody_gaps (gs : List Nat) (b : Nat) :
    sepBody gs b = true :: (gaps gs++xs b) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [sepBody,ih,gaps,gap]
    simp only [List.append_assoc,List.cons_append]
    have h : xs (g+2) = xs (g+1)++x := (xs_snoc (g+1)).symm
    rw [h]
    simp only [List.append_assoc,List.cons_append]
    rfl

theorem section_double (gs : List Nat) (b : Nat) :
    SectionLanguage ([true,true]++gaps gs++xs b) := by
  obtain ⟨p,R,n,h⟩ := path_gaps_D gs b
  exact ⟨.double,p,gaps gs++xs b,R,n,h,by rfl⟩

theorem section_single (a : Nat) (gs : List Nat) (b : Nat) :
    SectionLanguage ([true]++xs a++y++gaps gs++xs b) := by
  obtain ⟨p,R,n,h⟩ := path_gaps_D gs b
  have h1 := (path_alts_B a).cat (LeftPath.byEdge h)
  refine ⟨.single,p,_,_,_,h1,?_⟩
  simp only [LeftInit.word,List.append_assoc,List.cons_append]

theorem section_gapWord (a : Nat) (gs : List Nat) (b : Nat) :
    SectionLanguage (gapWord a gs b) := by
  rw [gapWord,sepWord,sepBody_gaps]
  cases a with
  | zero => exact section_double gs b
  | succ a =>
    have h := section_single a gs b
    rw [show xs (a+1)=xs a++x from (xs_snoc a).symm]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem section_double_sep (a : Nat) (gs : List Nat) (b : Nat) :
    SectionLanguage (true::true::sepWord (a+2) gs b) := by
  have h := section_double (a::gs) b
  rw [sepWord,sepBody_gaps]
  rw [show xs (a+2)=xs (a+1)++x from (xs_snoc (a+1)).symm]
  simpa only [gaps,gap,List.append_assoc,List.cons_append,List.nil_append] using h

theorem normal_B_gap (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ∃ n W, run v n (rc B (gapWord a gs b) []) = some (rc B W []) ∧ SectionLanguage W :=
  ⟨0,_,rfl,section_gapWord a gs b⟩

theorem normal_A_gap (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ∃ n W, run v n (rc A (gapWord (a+2) gs b) []) = some (rc B W []) ∧ SectionLanguage W :=
  ⟨1,_,rfl,section_double_sep a gs b⟩

theorem normal_C_gap (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ∃ n W, run v n (rc C (sepWord (a+2) gs b) []) = some (rc B W []) ∧ SectionLanguage W :=
  ⟨2,_,rfl,section_double_sep a gs b⟩

theorem normal_B_alt (v : Variant) (b : Nat) :
    ∃ n W, run v n (rc B (true::xs b) []) = some (rc B W []) ∧ SectionLanguage W := by
  refine ⟨0,_,rfl,.single,B,xs b,xs b,2*b,path_alts_B b,rfl⟩

theorem normal_A_alt (v : Variant) (b : Nat) :
    ∃ n W, run v n (rc A (true::xs b) []) = some (rc B W []) ∧ SectionLanguage W :=
  ⟨1,_,rfl,section_double [] b⟩

theorem normal_C_alt (v : Variant) (b : Nat) :
    ∃ n W, run v n (rc C (xs b) []) = some (rc B W []) ∧ SectionLanguage W :=
  ⟨2,_,rfl,section_double [] b⟩

theorem normal_B_zero_alt (v : Variant) (b : Nat) :
    ∃ n W, run v n (rc B (zeroWord (xs (b+2))) []) = some (rc B W []) ∧ SectionLanguage W := by
  refine ⟨0,_,rfl,.special,B,xs b,xs b,2*b,path_alts_B b,rfl⟩

/-- Guarded zero repair at the section: the next separator is either
    the end of the special prefix or lies after further singleton runs. -/
theorem normal_B_zero_gap (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ∃ n W, run v n (rc B (zeroWord (sepWord (a+2) gs b)) []) = some (rc B W []) ∧ SectionLanguage W := by
  refine ⟨0,_,rfl,?_⟩
  rw [sepWord,sepBody_gaps]
  cases a with
  | zero =>
    obtain ⟨p,R,n,h⟩ := path_gaps_D gs b
    exact ⟨.specialDouble,p,gaps gs++xs b,R,n,h,rfl⟩
  | succ a =>
    obtain ⟨p,R,n,h⟩ := path_gaps_D gs b
    have h1 := (path_alts_B a).cat (LeftPath.byEdge h)
    refine ⟨.special,p,_,_,_,h1,?_⟩
    simp only [zeroWord,LeftInit.word,xs,List.cons_append,List.append_assoc,List.nil_append,
      show a+1+2=(a+1)+2 by rfl]
    rw [show xs (a+1)=xs a++x from (xs_snoc a).symm]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms normal_B_gap
#print axioms normal_A_gap
#print axioms normal_C_gap
#print axioms normal_B_zero_gap
end BB6.Agent43.PairedGapSweep
