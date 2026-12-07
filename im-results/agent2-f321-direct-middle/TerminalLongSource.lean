import TerminalLongArithmetic
import LongParametricSource
set_option maxHeartbeats 600000
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321Monotone
open BB6.Agent2F321AlternatingBudget

private theorem target_exponential' (m : Nat) (hm : 21≤m) :
    32*(m+2)<2^m := by
  have h := Nat.lt_two_pow_self (n:=m-10)
  have he : m=(m-10)+10 := by omega
  have hp : 2^m=2^(m-10)*1024 := by
    rw [←show (2:Nat)^10=1024 by decide,←Nat.pow_add]
    congr 1 <;> omega
  rw [hp]
  omega

private theorem p2dvd' {n m : Nat} (h : n≤m) :
    (2:Int)^n∣2^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1
  omega

/-- The terminal Far block can be stripped before any assumption about
the leading High scale, so the subsequent scale classification is not
circular. -/
theorem terminal_target_strip {k g x y A D : Nat}
    (hs : Guarded (List.replicate g .far) x y A D)
    (ht : 7*A+42*k+58=16*2^(24*k+21)) :
    let m := 24*k+21
    let M := m-2*g
    ∃ L : Int, 3≤M ∧ M+2*g=m ∧ 0<L ∧ L≤42*(k:Int)+44 ∧
      2^(2*g)*L=42*(k:Int)+44 ∧ 7*((x:Int)+2)+L=16*2^M := by
  let m := 24*k+21
  let M := m-2*g
  let G : Int := 2^(2*g)
  let L0 : Int := 42*(k:Int)+44
  have hm : 21≤m := by dsimp [m]; omega
  have hG := Int.pow_pos (n:=2) (m:=2*g) (by decide)
  change 0<G at hG
  have hf := guarded_eval hs
  rw [far_prefix_run] at hf
  have hU := congrArg Prod.fst hf
  simp only at hU
  have hU' : (A:Int)+2=G*((x:Int)+2) := by
    unfold G
    rw [Int.pow_mul,show (2:Int)^2=4 by decide]
    exact hU.symm
  have hti : 7*(A:Int)+42*(k:Int)+58=16*2^m := by exact_mod_cast ht
  have hti' : G*(7*((x:Int)+2))+L0=16*2^m := by
    rw [show G*(7*((x:Int)+2))=7*(G*((x:Int)+2)) by ac_rfl,←hU']
    dsimp [L0]
    omega
  have hsmall : L0<2^(m-2) := by
    have hh := target_exponential' m hm
    have hh' : 32*((m:Int)+2)<2^m := by exact_mod_cast hh
    have he : (2:Int)^m=2^(m-2)*4 := by
      rw [show m=m-2+2 by omega,Int.pow_add]; rfl
    rw [he] at hh'
    dsimp [m,L0] at *
    omega
  have hgm : 2*g<m-2 := by
    by_cases h : 2*g<m-2
    · exact h
    · exfalso
      have h1 := p2dvd' (show m-2≤2*g by omega)
      have h2 := p2dvd' (show m-2≤m by omega)
      have h3 : (2:Int)^(m-2)∣16*2^m := Int.dvd_trans h2 (Int.dvd_mul_left _ _)
      have h4 : (2:Int)^(m-2)∣G*(7*((x:Int)+2)) :=
        Int.dvd_trans h1 (Int.dvd_mul_right _ _)
      have hh := Int.dvd_sub h3 h4
      rw [←hti',show G*(7*((x:Int)+2))+L0-G*(7*((x:Int)+2))=L0 by omega] at hh
      have hz := Int.emod_eq_zero_of_dvd hh
      rw [Int.emod_eq_of_lt (by dsimp [L0]; omega) hsmall] at hz
      dsimp [L0] at hz
      omega
  have hM : 3≤M := by dsimp [M]; omega
  have hpow : (2:Int)^m=G*2^M := by
    unfold G
    rw [←Int.pow_add]
    congr 1
    dsimp [M]; omega
  let L : Int := 16*2^M-7*((x:Int)+2)
  have hL : G*L=L0 := by
    dsimp [L]
    rw [Int.mul_sub,show G*(16*2^M)=16*(G*2^M) by ac_rfl,←hpow]
    omega
  have hLpos : 0<L := by
    by_cases h : L≤0
    · have hp := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤G by omega) h
      dsimp [L0] at hL
      omega
    · omega
  have hLL := Int.mul_le_mul_of_nonneg_right (show 1≤G by omega) (show 0≤L by omega)
  rw [Int.one_mul,hL] at hLL
  change ∃ L : Int, 3≤M ∧ M+2*g=m ∧ 0<L ∧ L≤L0 ∧ G*L=L0 ∧ 7*((x:Int)+2)+L=16*2^M
  exact ⟨L,hM,by dsimp [M]; omega,hLpos,hLL,hL,by dsimp [L]; omega⟩

private theorem weight_append' (v w : List Letter) :
    wordWeight (v++w)=wordWeight v+wordWeight w := by
  simp [wordWeight,List.map_append,List.sum_append]

theorem scaled_length_bounds {m b r j M g : Nat}
    (hb : 2≤b) (hr : 2*r≤m+2)
    (hbig : scaledCut b (M/(b+2*r)) j g+scaledExp b (M/(b+2*r)) g+2≤b+2*r) :
    2≤r ∧ b≤m ∧ b+2*r≤2*m+2 ∧ b+2*r≤4*r := by
  have hE : b+7≤scaledExp b (M/(b+2*r)) g := by
    unfold scaledExp
    have hh := Nat.mul_le_mul_left b (Nat.succ_le_succ (Nat.zero_le (M/(b+2*r))))
    simp at hh
    omega
  have hd : b+scaledExp b (M/(b+2*r)) g+1≤scaledCut b (M/(b+2*r)) j g := by
    unfold scaledCut
    have := Nat.le_max_right (j+12) (scaledExp b (M/(b+2*r)) g)
    omega
  omega

/-- Leading-scale restriction survives the additional final Far block. -/
theorem terminal_leading_labels {k j h z c a d A D r g : Nat} {v : List Letter}
    (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded ((List.replicate r .far++v)++List.replicate g .far) a d A D)
    (hb : 2≤wordWeight v)
    (hbig : scaledCut (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) j g+
      scaledExp (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) g+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) :
    (c=2 ∧ h=24*k+21 ∧ d+3=5*2^(24*k+21))∨
    (c=1 ∧ h=24*k+22 ∧ d+3=8*2^(24*k+21)) := by
  let m := 24*k+21
  let P := 2^m
  have ht' : 7*A+42*k+58=16*P := ht
  have hcap : 7*(A+D+5)<64*P := by omega
  have hs' : Guarded (List.replicate r .far++(v++List.replicate g .far)) a d A D := by
    simpa only [List.append_assoc] using hs
  have hrl := far_length_bound hs' hcap
  have ⟨hr,hb',hN,_⟩ := scaled_length_bounds hb hrl hbig
  obtain ⟨x,y,hpre,htail⟩ := guarded_split hs
  obtain ⟨L,hM,hMg,_,_,_,_⟩ := terminal_target_strip htail ht
  have hls := two_far_low_scale hr hs'
  have hwr := guarded_weight_rank hs
  rw [weight_append',replicate_far_weight,
    show wordWeight (List.replicate g .far)=2*g by
      simpa only [List.append_nil,wordWeight,List.map_nil,List.sum_nil,Nat.add_zero] using replicate_far_weight g []] at hwr
  have hP := target_exponential' m (by omega)
  change 32*(m+2)<P at hP
  have hW : 4*P<d+3 := by omega
  have ⟨hh,hW'⟩ := leading_scale_bound hc h0 hs hcap
  have hw := (highBalance h0).2
  have hh' : m≤h := by
    by_cases hlt : h<m
    · have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show h+1≤m by omega)
      rw [Nat.pow_succ] at hp
      change 2^h*2≤P at hp
      rcases hc with h1|h2
      · rw [h1] at hw; omega
      · rw [h2] at hw; omega
    · omega
  by_cases he : h=m
  · rw [he] at hw
    change d+3=P*(c+3) at hw
    rcases hc with h1|h2
    · rw [h1] at hw
      omega
    · rw [h2] at hw
      exact Or.inl ⟨h2,he,by omega⟩
  · have he' : h=m+1 := by omega
    rw [he',Nat.pow_succ] at hw
    change d+3=P*2*(c+3) at hw
    rcases hc with h1|h2
    · rw [h1] at hw
      exact Or.inr ⟨h1,he',by omega⟩
    · rw [h2] at hw
      omega

/-- Authentic-source compression with a nonempty terminal Far block.
The source guards, rank bound, root signature and exact target are all
retained. Only the stated separated region is covered. -/
theorem terminal_source_parametric {k j h z c a d A D r g : Nat} {v : List Letter}
    (hr : Root z c) (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded ((List.replicate r .far++v)++List.replicate g .far) a d A D)
    (hv0 : ∃ w, v=.high::w) (hv1 : ∃ w, v=w++[.high])
    (hb : 2≤wordWeight v) (hg : 1≤g) (hj : k+1≤2^j)
    (hbig : scaledCut (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) j g+
      scaledExp (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) g+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) (hphase : (D-A)%2=1) :
    let b := wordWeight v
    let n := b+2*r
    let m := 24*k+21
    let M := m-2*g
    let t := M/n
    let s := M%n
    let δ := n-s
    let e := t+1
    let q := (coeffs v).q
    let f := (coeffs v).offset
    let G : Int := 2^(2*g)
    b%2=0 ∧ q≤(t:Int) ∧ e<j+7 ∧ 2^b≤2*(j+7) ∧
    12*G*q<(e:Int) ∧ G*q^e<42*(k:Int)+44 ∧
    1≤δ ∧ δ%2=1 ∧ δ<n ∧ n*e=M+δ ∧ M+2*g=m ∧
    ∃ C L u : Int,
      (C=5 ∧ c=2 ∧ h=m ∨ C=8 ∧ c=1 ∧ h=m+1) ∧
      0<L ∧ G*L=42*(k:Int)+44 ∧ 2≤u ∧ u%2=0 ∧ u%8≠0 ∧
      16+7*C*G*q=2^δ*u ∧ q*(42*(r:Int)+u*q^t)=L+7*f ∧
      14*(r:Int)*((e:Int)-12*G*q)=
        4*G*u*q^e-7*(b:Int)*(e:Int)-14*(g:Int)+7*(δ:Int)-29-28*G*f := by
  let b := wordWeight v
  let n := b+2*r
  let m := 24*k+21
  let M := m-2*g
  let t := M/n
  let s := M%n
  let δ := n-s
  let e := t+1
  let q := (coeffs v).q
  let f := (coeffs v).offset
  let G : Int := 2^(2*g)
  have hcap : 7*(A+D+5)<64*2^m := by dsimp [m]; omega
  have hs' : Guarded (List.replicate r .far++(v++List.replicate g .far)) a d A D := by
    simpa only [List.append_assoc] using hs
  have hrl := far_length_bound hs' hcap
  have ⟨hr2,hbm,_,hn4⟩ := scaled_length_bounds hb hrl hbig
  obtain ⟨x,y,hpre,htail⟩ := guarded_split hs
  obtain ⟨L,hM,hMg,hL0,hLL,hL,ht'⟩ := terminal_target_strip htail ht
  change 3≤M at hM
  change M+2*g=m at hMg
  change G*L=42*(k:Int)+44 at hL
  change 7*((x:Int)+2)+L=16*2^M at ht'
  have hlabels := terminal_leading_labels hc h0 hs hb hbig ht hlo hhi
  obtain ⟨C,hC,hw⟩ : ∃ C : Int,
      (C=5 ∧ c=2 ∧ h=m ∨ C=8 ∧ c=1 ∧ h=m+1) ∧ (d:Int)+3=C*2^m := by
    rcases hlabels with ⟨hc,hh,hd⟩|⟨hc,hh,hd⟩
    · exact ⟨5,Or.inl ⟨rfl,hc,hh⟩,by exact_mod_cast hd⟩
    · exact ⟨8,Or.inr ⟨rfl,hc,hh⟩,by exact_mod_cast hd⟩
  have hG := Int.pow_pos (n:=2) (m:=2*g) (by decide)
  change 0<G at hG
  have hpow : (2:Int)^m=G*2^M := by
    unfold G
    rw [←Int.pow_add]
    congr 1
    omega
  have hw' : (d:Int)+3=(C*G)*2^M := by rw [hw,hpow,Int.mul_assoc]
  have hE := far_prefix_equation hw' (guarded_eval hpre) ht'
  change 7*(2^(2*r+b)-q)*((a:Int)+2+((d:Int)+3))=
    (16+7*2^(2*r+b)*(C*G))*2^M+42*(r:Int)*q-(L+7*f) at hE
  rw [show 2*r+b=n by dsimp [n]; omega] at hE
  have hrank := (highBalance h0).1
  let B : Int := (z:Int)+2+(c:Int)+3+(h:Int)
  have hB : (a:Int)+2+((d:Int)+3)=B := by dsimp [B]; omega
  rw [hB,←Int.mul_assoc (7*2^n) C G] at hE
  have hmod : (2^n-q)∣(16+7*(C*G)*q)*2^M+42*(r:Int)*q-(L+7*f) := by
    refine ⟨7*B-7*C*G*2^M,?_⟩
    grind
  have hH : c+3+h=m+5 := by rcases hC with h|h <;> omega
  have hW : 5*2^m≤d+3 := by
    rcases hlabels with ⟨_,_,hd⟩|⟨_,_,hd⟩ <;> change _= _*2^m at hd <;> omega
  have hex : m+16<5*2^m := by
    have hh := Nat.lt_two_pow_self (n:=m)
    have hm : 21≤m := by dsimp [m]; omega
    omega
  have hz : 8<z+2 := by omega
  have hroot := root_small_parity hr hc
  have hze : (z+2)%2=0 := by rcases hroot with h|h <;> omega
  have hBe : B%2=0 := by dsimp [B,m] at *; omega
  have hB8 : B%8≠0 := by
    intro hbad
    have hZ6 : (z+2)%8=6 := by dsimp [m,B] at *; omega
    rcases hc with h1|h2
    · have hshift : ShiftRoot (z+2) 1 := by
        refine ⟨by omega,?_⟩
        simpa [h1] using hr
      exact root_one_not_six_mod8 hshift hz hZ6
    · rcases hroot with h|h
      · omega
      · have hh := h.2 h2
        omega
  obtain ⟨X,Y,hp1,hp2⟩ := guarded_split hpre
  have hF1 := guarded_eval hp1
  rw [far_prefix_run] at hF1
  have hF1a := congrArg Prod.fst hF1
  have hF1b := congrArg Prod.snd hF1
  simp only at hF1a hF1b
  have hF2 := guarded_eval htail
  rw [far_prefix_run] at hF2
  have hF2a := congrArg Prod.fst hF2
  have hF2b := congrArg Prod.snd hF2
  simp only at hF2a hF2b
  have htailrank := guarded_sum_exact hp2
  have hS : (coeffs v).cost%2=0 := by omega
  have hpar := (word_mod_invariant v).1
  have hb2 : b%2=0 := by dsimp [b]; omega
  have hq2 := tail_odd hv1 (by omega : 1≤wordWeight v)
  obtain ⟨w,hv⟩ := hv0
  have hco := high_head_bounds w
  rw [←hv] at hco
  change 2^b≤2*q ∧ q<2^b ∧ 1≤(coeffs v).cost ∧
    (coeffs v).cost≤3*(b:Int) ∧ -(3*(b:Int))*q≤f ∧ f≤q at hco
  have hq : 3≤q := by
    have hh : (4:Int)≤2^b := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hb
    dsimp [q] at *
    omega
  have hCG : 0≤C*G ∧ C*G≤8*2^(2*g) := by
    have hc0 : 0≤C ∧ C≤8 := by rcases hC with h|h <;> omega
    exact ⟨Int.mul_nonneg hc0.1 (by omega),Int.mul_le_mul_of_nonneg_right hc0.2 (by omega)⟩
  have hsplit := scaled_long_split (g:=g) (m:=M) (by omega : 0<r) (by omega : 1≤b)
    hbm (by dsimp [m] at hrl; omega : r≤24*k+23) hCG ⟨hL0,hLL⟩
    ⟨by omega,hco.2.1⟩ ⟨hco.2.2.2.2.1,hco.2.2.2.2.2⟩ hj hbig hmod
  change (16+7*(C*G)*q)*q^t*2^s+42*(r:Int)*q=L+7*f ∨
    ∃ x, 0≤x ∧ x≤(16+7*(C*G)*q)*q^t ∧
      (16+7*(C*G)*q)*q^t*2^s=2^n*x ∧ q*(42*(r:Int)+x)=L+7*f at hsplit
  rw [←Int.mul_assoc 7 C G] at hsplit
  have hC' : C=5∨C=8 := by rcases hC with h|h <;> omega
  obtain ⟨hd1,hd2,u,hu0,hu2,hu8,hu,huq⟩ :=
    terminal_root_high (m:=M) hg hM (by dsimp [m] at hMg; omega) hb2
      (by omega) hC' (by omega : 0<q) hq2 hB8 hBe hE hsplit
  change 1≤δ at hd1
  change δ%2=1 at hd2
  have hspos : 0<s := by
    have hslt : s<n := Nat.mod_lt M (by dsimp [n]; omega)
    have hmt : n*t+s=M := Nat.div_add_mod M n
    have hn2 : n%2=0 := by dsimp [n]; omega
    have hnt : (n*t)%2=0 := by rw [Nat.mul_mod,hn2]; simp
    dsimp [m] at hMg
    omega
  have hdlt : δ<n := by dsimp [δ]; omega
  have hne : n*e=M+δ := by
    dsimp [e]
    rw [Nat.mul_add,Nat.mul_one]
    have hmt : n*t+s=M := Nat.div_add_mod M n
    have hslt : s<n := Nat.mod_lt M (by dsimp [n]; omega)
    dsimp [δ]; omega
  have hbq : (b:Int)≤q := by
    have hh := high_head_min_complement w
    have hbw : b=wordWeight w+1 := by dsimp [b]; rw [hv]; simp [wordWeight,bitWeight]; omega
    have hp : (wordWeight w:Int)<2^wordWeight w := by exact_mod_cast Nat.lt_two_pow_self (n:=wordWeight w)
    have hhp : 0<(2:Int)^highCount w := Int.pow_pos (by decide)
    dsimp [q]
    rw [←hv] at hh
    omega
  obtain ⟨hqt,hej,hbe,heG,hqG,hrr⟩ := terminal_parametric hg hM hMg hL (by omega : 0<r)
    hb hq hbq hco.1 hco.2.2.2.2.2 (by omega : 2≤u) hn4 ⟨hd1,hdlt⟩ hne huq hj
  exact ⟨hb2,hqt,hej,hbe,heG,hqG,hd1,hd2,hdlt,hne,hMg,C,L,u,hC,hL0,hL,by omega,hu2,hu8,hu,huq,hrr⟩

#print axioms terminal_source_parametric
#print axioms terminal_target_strip
#print axioms terminal_leading_labels
end BB6.Agent2F321LongTail
