import LongCandidateBounds
import WordRosterSource
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar

theorem guarded_split {u v : List Letter} {a d A D : Nat}
    (hs : Guarded (u++v) a d A D) :
    ∃ B E, Guarded u a d B E ∧ Guarded v B E A D := by
  induction u generalizing a d with
  | nil => exact ⟨a,d,.nil a d,hs⟩
  | cons l u ih =>
    cases l with
    | high =>
      cases hs with
      | high hg ht =>
        obtain ⟨B,E,hB,hE⟩ := ih ht
        exact ⟨B,E,.high hg hB,hE⟩
    | far =>
      cases hs with
      | far hg ht =>
        obtain ⟨B,E,hB,hE⟩ := ih ht
        exact ⟨B,E,.far hg hB,hE⟩

theorem guarded_weight_rank {w a d A D} (hs : Guarded w a d A D) :
    A+D≤a+d+3*wordWeight w := by
  induction hs <;> simp [wordWeight,bitWeight] at * <;> omega

theorem replicate_far_weight (r : Nat) (v : List Letter) :
    wordWeight (List.replicate r .far++v)=2*r+wordWeight v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    change 2+wordWeight (List.replicate r .far++v)=2*(r+1)+wordWeight v
    rw [ih]
    omega

theorem far_length_bound {m r a d A D : Nat} {v : List Letter}
    (hs : Guarded (List.replicate r .far++v) a d A D)
    (hcap : 7*(A+D+5)<64*2^m) : 2*r≤m+2 := by
  obtain ⟨B,E,h1,h2⟩ := guarded_split hs
  have he := guarded_eval h1
  rw [far_prefix_run] at he
  have hb := congrArg Prod.fst he
  simp at hb
  have hh : B+2=4^r*(a+2) := by exact_mod_cast hb.symm
  have hp : 2*4^r≤B+2 := by
    have := Nat.mul_le_mul_left (4^r) (show 2≤a+2 by omega)
    rw [hh,Nat.mul_comm 2]
    exact this
  have hr := guarded_rank h2
  have hbig : 2^(2*r+1)<2^(m+4) := by
    rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^2=4 by decide,
        Nat.pow_add,show (2:Nat)^4=16 by decide]
    omega
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mp hbig
  omega

theorem two_far_low_scale {r a d A D : Nat} {v : List Letter}
    (hr : 2≤r) (hs : Guarded (List.replicate r .far++v) a d A D) :
    15*(a+d+5)≤16*(d+3)+6 := by
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ,List.cons_append] at hs
      cases hs with
      | far hg htail =>
        cases htail with
        | far hg' ht => omega

private theorem target_exponential (m : Nat) (hm : 21≤m) :
    32*(m+2)<2^m := by
  have h := Nat.lt_two_pow_self (n:=m-10)
  have he : m=(m-10)+10 := by omega
  have hp : 2^m=2^(m-10)*1024 := by
    rw [←show (2:Nat)^10=1024 by decide,←Nat.pow_add]
    congr 1 <;> omega
  rw [hp]
  omega

theorem separated_length_bounds {m b r j : Nat}
    (hb : 2≤b) (hr : 2*r≤m+2)
    (hbig : longCut b (m/(b+2*r)) j+longExp b (m/(b+2*r))+2≤b+2*r) :
    2≤r ∧ b≤m ∧ b+2*r≤2*m+2 := by
  have hE : b+7≤longExp b (m/(b+2*r)) := by
    unfold longExp
    have hh := Nat.mul_le_mul_left b (Nat.succ_le_succ (Nat.zero_le (m/(b+2*r))))
    simp at hh
    omega
  have hd : b+longExp b (m/(b+2*r))+1≤longCut b (m/(b+2*r)) j := by
    unfold longCut
    have := Nat.le_max_right (j+12) (longExp b (m/(b+2*r)))
    omega
  omega

theorem long_leading_labels {k j h z c a d A D r : Nat} {v : List Letter}
    (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded (List.replicate r .far++v) a d A D)
    (hb : 2≤wordWeight v)
    (hbig : longCut (wordWeight v) ((24*k+21)/(wordWeight v+2*r)) j+
      longExp (wordWeight v) ((24*k+21)/(wordWeight v+2*r))+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) :
    (c=2 ∧ h=24*k+21 ∧ d+3=5*2^(24*k+21))∨
    (c=1 ∧ h=24*k+22 ∧ d+3=8*2^(24*k+21)) := by
  let m := 24*k+21
  let P := 2^m
  have ht' : 7*A+42*k+58=16*P := ht
  have hcap : 7*(A+D+5)<64*P := by omega
  have hrl := far_length_bound hs hcap
  have ⟨hr,hb',hN⟩ := separated_length_bounds hb hrl hbig
  have hls := two_far_low_scale hr hs
  have hwr := guarded_weight_rank hs
  rw [replicate_far_weight] at hwr
  have hP := target_exponential m (by omega)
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

#print axioms long_leading_labels

theorem tail_odd {v : List Letter} (hv : ∃ w, v=w++[.high]) (hb : 1≤wordWeight v) :
    (coeffs v).q%2=1 := by
  obtain ⟨w,rfl⟩ := hv
  rw [coeffs_snoc]
  simp [advance]

theorem source_long_candidates {k j h z c a d A D r : Nat} {v : List Letter}
    (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded (List.replicate r .far++v) a d A D)
    (hv0 : ∃ w, v=.high::w) (hv1 : ∃ w, v=w++[.high])
    (hb : 2≤wordWeight v) (hj : k+1≤2^j)
    (hbig : longCut (wordWeight v) ((24*k+21)/(wordWeight v+2*r)) j+
      longExp (wordWeight v) ((24*k+21)/(wordWeight v+2*r))+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) :
    let b := wordWeight v
    let n := b+2*r
    let m := 24*k+21
    let t := m/n
    let s := m%n
    let q := (coeffs v).q
    let f := (coeffs v).offset
    let L : Int := 42*(k:Int)+44
    let T := L+7*f
    ∃ C : Int, (C=5 ∧ c=2 ∧ h=m ∨ C=8 ∧ c=1 ∧ h=m+1) ∧
      7*(2^n-q)*((z:Int)+2+(c:Int)+3+(h:Int))=
        (16+7*2^n*C)*2^m+42*(r:Int)*q-T ∧
      35*(r:Int)*q<L ∧ q≤(t:Int) ∧ t<j+10 ∧ 2^b≤2*(j+10) ∧ q∣T ∧
      (let K := (16+7*C*q)*q^t
       (1≤t ∧ s<j+7 ∧ K*2^s+42*(r:Int)*q=T) ∨
       ∃ delta x, 1≤delta ∧ delta≤3 ∧ delta=n-s ∧ 0<x ∧
         K=2^delta*x ∧ q*(42*(r:Int)+x)=T) := by
  let b := wordWeight v
  let n := b+2*r
  let m := 24*k+21
  let t := m/n
  let s := m%n
  let q := (coeffs v).q
  let f := (coeffs v).offset
  let L : Int := 42*(k:Int)+44
  let T := L+7*f
  have hlabel := long_leading_labels hc h0 hs hb hbig ht hlo hhi
  have hcap : 7*(A+D+5)<64*2^m := by dsimp [m]; omega
  have hrl := far_length_bound hs hcap
  have ⟨hr,hb',hN⟩ := separated_length_bounds hb hrl hbig
  obtain ⟨C,hC,hw⟩ : ∃ C : Int,
      (C=5 ∧ c=2 ∧ h=m ∨ C=8 ∧ c=1 ∧ h=m+1) ∧
      (d:Int)+3=C*2^m := by
    rcases hlabel with ⟨hc,hh,hd⟩|⟨hc,hh,hd⟩
    · exact ⟨5,Or.inl ⟨rfl,hc,hh⟩,by exact_mod_cast hd⟩
    · exact ⟨8,Or.inr ⟨rfl,hc,hh⟩,by exact_mod_cast hd⟩
  have he := far_prefix_equation hw (guarded_eval hs)
    (show 7*((A:Int)+2)+L=16*2^m by
      have hh : (7:Int)*(A:Int)+42*(k:Int)+58=16*2^m := by exact_mod_cast ht
      dsimp [L]; omega)
  change 7*(2^(2*r+b)-q)*((a:Int)+2+((d:Int)+3))=
      (16+7*2^(2*r+b)*C)*2^m+42*(r:Int)*q-T at he
  rw [show 2*r+b=n by dsimp [n]; omega] at he
  have hrank := (highBalance h0).1
  have he' : (a:Int)+2+((d:Int)+3)=(z:Int)+2+(c:Int)+3+(h:Int) := by omega
  rw [he'] at he
  have hmod : (2^n-q)∣(16+7*C*q)*2^m+42*(r:Int)*q-T := by
    refine ⟨7*((z:Int)+2+(c:Int)+3+(h:Int))-7*C*2^m,?_⟩
    grind
  obtain ⟨w,hv⟩ := hv0
  have hh := high_head_bounds w
  rw [←hv] at hh
  change 2^b≤2*q ∧ q<2^b ∧ 1≤(coeffs v).cost ∧
      (coeffs v).cost≤3*(b:Int) ∧ -(3*(b:Int))*q≤f ∧ f≤q at hh
  have hq : 0<q := by have hp : 0<(2:Int)^b := Int.pow_pos (by decide); omega
  have hco : C=4∨C=5∨C=8 := by rcases hC with h|h <;> omega
  have hh' := long_candidate_bounds (by omega : 0<r) hb hb' (by dsimp [m] at hrl; omega)
    hco ⟨hq,hh.2.1⟩ (tail_odd hv1 (by omega)) hh.1
    ⟨hh.2.2.2.2.1,hh.2.2.2.2.2⟩ hj hbig hmod
  exact ⟨C,hC,he,hh'⟩

#print axioms source_long_candidates
end BB6.Agent2F321LongTail
