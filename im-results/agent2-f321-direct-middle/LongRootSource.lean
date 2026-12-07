import LongWordSource
import LongRootArithmetic
import RootTailWindows
set_option maxHeartbeats 500000
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321Monotone
open BB6.Agent2F321AlternatingBudget

theorem guarded_sum_exact {v : List Letter} {a d A D : Nat}
    (hs : Guarded v a d A D) :
    (A:Int)+(D:Int)=(a:Int)+(d:Int)+(coeffs v).cost := by
  have he := guarded_eval hs
  rw [run_formula] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [eval] at h1 h2
  omega

private theorem cost_even_of_phase {k h z c a d A D B E r : Nat} {S : Int}
    (hH : c+3+h=24*k+26) (hze : (z+2)%2=0)
    (hphase : (D-A)%2=1) (hlo : A+1≤D)
    (hrank : a+d=z+c+h)
    (hprank : (B:Int)+(E:Int)=(a:Int)+(d:Int)+6*(r:Int))
    (htailrank : (A:Int)+(D:Int)=(B:Int)+(E:Int)+S) :
    S%2=0 := by omega

theorem long_root_extremal {k j h z c a d A D r : Nat} {v : List Letter}
    (hr : Root z c) (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded (List.replicate r .far++v) a d A D)
    (hv0 : ∃ w, v=.high::w) (hv1 : ∃ w, v=w++[.high])
    (hb : 2≤wordWeight v) (hj : k+1≤2^j)
    (hbig : longCut (wordWeight v) ((24*k+21)/(wordWeight v+2*r)) j+
      longExp (wordWeight v) ((24*k+21)/(wordWeight v+2*r))+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) (hphase : (D-A)%2=1) :
    let b := wordWeight v
    let n := b+2*r
    let m := 24*k+21
    let t := m/n
    let s := m%n
    let q := (coeffs v).q
    let f := (coeffs v).offset
    let T : Int := 42*(k:Int)+44+7*f
    b%2=0 ∧ q≤(t:Int) ∧ t<j+10 ∧ 2^b≤2*(j+10) ∧ q∣T ∧
    ((c=2 ∧ h=m ∧ s=1 ∧ 1≤t ∧ 2*(16+35*q)*q^t+42*(r:Int)*q=T) ∨
     (c=1 ∧ h=m+1 ∧ s+1=n ∧ 4*(2+7*q)*q^(t+1)+42*(r:Int)*q=T)) := by
  let b := wordWeight v
  let n := b+2*r
  let m := 24*k+21
  let t := m/n
  let s := m%n
  let q := (coeffs v).q
  let f := (coeffs v).offset
  let T : Int := 42*(k:Int)+44+7*f
  obtain ⟨C,hC,he,h35,hqt,htj,hbj,hdiv,hsplit⟩ :=
    source_long_candidates hc h0 hs hv0 hv1 hb hj hbig ht hlo hhi
  change (C=5 ∧ c=2 ∧ h=m ∨ C=8 ∧ c=1 ∧ h=m+1) at hC
  change 7*(2^n-q)*((z:Int)+2+(c:Int)+3+(h:Int))=
    (16+7*2^n*C)*2^m+42*(r:Int)*q-T at he
  have hH : c+3+h=m+5 := by rcases hC with h|h <;> omega
  have hcap : 7*(A+D+5)<64*2^m := by dsimp [m]; omega
  have hlabels := long_leading_labels hc h0 hs hb hbig ht hlo hhi
  have hW : 5*2^m≤d+3 := by
    rcases hlabels with ⟨_,_,hd⟩|⟨_,_,hd⟩ <;> change _= _*2^m at hd <;> omega
  have hrank := (highBalance h0).1
  have hex : m+16<5*2^m := by
    have hh := Nat.lt_two_pow_self (n:=m)
    have hm : 21≤m := by dsimp [m]; omega
    omega
  have hz : 8<z+2 := by omega
  have hroot := root_small_parity hr hc
  have hze : (z+2)%2=0 := by rcases hroot with h|h <;> omega
  have hB8 : ((z:Int)+2+(c:Int)+3+(h:Int))%8≠0 := by
    intro hbad
    have hZ6 : (z+2)%8=6 := by dsimp [m] at hH; omega
    rcases hc with h1|h2
    · have hshift : ShiftRoot (z+2) 1 := by
        refine ⟨by omega,?_⟩
        simpa [h1] using hr
      exact root_one_not_six_mod8 hshift hz hZ6
    · rcases hroot with h|h
      · omega
      · have hh := h.2 h2
        omega
  obtain ⟨B,E,hpref,htail⟩ := guarded_split hs
  have hp := guarded_eval hpref
  rw [far_prefix_run] at hp
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  simp only at hp1 hp2
  have hprank : (B:Int)+(E:Int)=(a:Int)+(d:Int)+6*(r:Int) := by omega
  have htailrank := guarded_sum_exact htail
  have hS : (coeffs v).cost%2=0 :=
    cost_even_of_phase (k:=k) (r:=r) (by dsimp [m] at hH; omega) hze hphase hlo hrank hprank htailrank
  have hm := (word_mod_invariant v).1
  have hb2 : b%2=0 := by dsimp [b]; omega
  obtain ⟨w,hv⟩ := hv1
  have hf2 := tail_final_parity (w:=w)
  rw [←hv] at hf2
  have hf2' : f%2=0 := by dsimp [f]; omega
  have hq2 := tail_odd ⟨w,hv⟩ (by omega : 1≤wordWeight v)
  have hq2' : q%2=1 := hq2
  have hrl := far_length_bound hs hcap
  have ⟨hr2,_,_⟩ := separated_length_bounds hb hrl hbig
  have hsplit' :
      (1≤t ∧ (16+7*C*q)*q^t*2^s+42*(r:Int)*q=T) ∨
      ∃ delta x, 1≤delta ∧ delta≤3 ∧ delta=n-s ∧ 0<x ∧
        (16+7*C*q)*q^t=2^delta*x ∧ q*(42*(r:Int)+x)=T := by
    rcases hsplit with h|h
    · exact Or.inl ⟨h.1,h.2.2⟩
    · exact Or.inr h
  have hC' : C=5∨C=8 := by rcases hC with h|h <;> omega
  have hres := root_extremal_split (k:=k) (r:=r) (b:=b) hC' hb2 (by omega)
    hq2' hf2' hB8 he hsplit'
  refine ⟨hb2,hqt,htj,hbj,hdiv,?_⟩
  rcases hres with ⟨h5,hs1,ht1,heq⟩|⟨h8,hs1,heq⟩
  · have hc2 : c=2 ∧ h=m := by rcases hC with h|h <;> omega
    exact Or.inl ⟨hc2.1,hc2.2,hs1,ht1,heq⟩
  · have hc1 : c=1 ∧ h=m+1 := by rcases hC with h|h <;> omega
    exact Or.inr ⟨hc1.1,hc1.2,hs1,heq⟩

#print axioms long_root_extremal
end BB6.Agent2F321LongTail
