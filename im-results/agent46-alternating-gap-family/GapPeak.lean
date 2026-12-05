import GapBorrow

namespace BB6Coverage.Agent46Gap

/-- Least credit for a complete normalized child profile and terminal query.
The profile records newly generated leading threes, including zero. -/
def peakCredit : List Nat → Nat
 | [] => 1
 | k::ks => max 1 (peakCredit ks+3-k)

def creditOK : Nat → List Nat → Prop
 | m, [] => 0<m
 | m, k::ks => 0<m ∧ 3≤m+k ∧ creditOK (m+k-3) ks

def creditEnd : Nat → List Nat → Nat
 | m, [] => m
 | m, k::ks => creditEnd (m+k-3) ks

def creditCharge : Nat → List Nat → Nat
 | _, [] => 0
 | m, k::ks => 10*m+creditCharge (m+k-3) ks

theorem peakCredit_pos (ks : List Nat) : 0<peakCredit ks := by
 cases ks <;> simp [peakCredit] <;> omega

theorem creditOK_iff_peak (m : Nat) (ks : List Nat) :
    creditOK m ks ↔ peakCredit ks≤m := by
 induction ks generalizing m with
 | nil => simp [creditOK,peakCredit]; omega
 | cons k ks ih =>
   have hp := peakCredit_pos ks
   simp only [creditOK,peakCredit,ih,Nat.max_le]
   omega

/-- Prefix-sum characterization: the guard checks every historical deficit,
not just the endpoint. -/
theorem creditOK_iff_prefix (m : Nat) (ks : List Nat) :
    creditOK m ks ↔ ∀ j, j≤ks.length → 3*j+1≤m+(ks.take j).sum := by
 induction ks generalizing m with
 | nil => simp [creditOK]; omega
 | cons k ks ih =>
   constructor
   · intro h j hj
     change 0<m ∧ 3≤m+k ∧ creditOK (m+k-3) ks at h
     cases j with
     | zero => simp; omega
     | succ j =>
       have h' := (ih _).mp h.2.2 j (by simp at hj; omega)
       simp only [List.take_succ_cons,List.sum_cons]
       omega
   · intro h
     have h0 := h 0 (by omega)
     have h1 := h 1 (by simp)
     simp at h0 h1
     change 0<m ∧ 3≤m+k ∧ creditOK (m+k-3) ks
     refine ⟨by omega,by omega,(ih _).mpr ?_⟩
     intro j hj
     have h' := h (j+1) (by simp; omega)
     simp only [List.take_succ_cons,List.sum_cons] at h'
     omega

theorem peakCredit_iff_prefix (m : Nat) (ks : List Nat) :
    peakCredit ks≤m ↔ ∀ j, j≤ks.length → 3*j+1≤m+(ks.take j).sum :=
  (creditOK_iff_peak m ks).symm.trans (creditOK_iff_prefix m ks)

theorem creditEnd_pos (m : Nat) (ks : List Nat) (h : creditOK m ks) :
    0<creditEnd m ks := by
 induction ks generalizing m with
 | nil => exact h
 | cons k ks ih => exact ih _ h.2.2

theorem creditEnd_balance (m : Nat) (ks : List Nat) (h : creditOK m ks) :
    creditEnd m ks+3*ks.length=m+ks.sum := by
 induction ks generalizing m with
 | nil => simp [creditEnd]
 | cons k ks ih =>
   change 0<m ∧ 3≤m+k ∧ creditOK (m+k-3) ks at h
   have h' := ih _ h.2.2
   simp only [creditEnd,List.length_cons,List.sum_cons]
   omega

/-- Stripped child queries, whose leading increment may be zero (e.g. 4).
A maximal stripping convention is not needed for soundness. -/
inductive ProfileTrace (v : Variant) : List Nat → List Nat → Nat → List Nat → Prop where
 | nil (G) : ProfileTrace v [] G 0 G
 | cons {k ks G H J c d} (step : canonical v G = .live c (threes k ++ H))
   (odd : ∃ x W, threes k ++ H = x::W ∧ 3≤x)
   (tail : ProfileTrace v ks H d J) : ProfileTrace v (k::ks) G (c+d) J

def profileFee : List Nat → Nat
 | [] => 0
 | k::ks => 10*k*ks.length+profileFee ks

theorem ProfileTrace.sound {v ks G c J} (h : ProfileTrace v ks G c J) :
    OddTrace v ks.length G (c+profileFee ks) (threes ks.sum ++ J) := by
 induction h with
 | nil => simp [profileFee]; exact OddTrace.nil _
 | @cons k ks G H J c d hs ho ht ih =>
   have hh := (OddTrace.one hs ho).join (ih.prefix k)
   rw [← List.append_assoc,← threes_add] at hh
   simp only [List.length_cons,List.sum_cons,profileFee]
   rw [show 1+ks.length=ks.length+1 by omega, show c+(d+profileFee ks+10*k*ks.length)=c+d+(10*k*ks.length+profileFee ks) by omega] at hh
   exact hh

theorem ProfileTrace.lift {v ks G c J} (h : ProfileTrace v ks G c J)
    (m n : Nat) (hm : creditOK m ks) :
    OddTrace v (5*ks.length) (threes n ++ 2::0::(threes m ++ G))
      (c+creditCharge m ks+wrapperFee n ks.length)
      (threes (n+6*ks.length) ++ 2::0::(threes (creditEnd m ks) ++ J)) := by
 induction h generalizing m n with
 | nil => simp [creditCharge,creditEnd,wrapperFee]; exact OddTrace.nil _
 | @cons k ks G H J c d hs ho ht ih =>
   change 0<m ∧ 3≤m+k ∧ creditOK (m+k-3) ks at hm
   obtain ⟨x,W,hw,hx⟩ := ho
   have hs' := hs
   rw [hw] at hs'
   have hp := prefixN_odd v G W c x (m-1) hx hs'
   rw [← hw] at hp
   have he : threes (m-1) ++ (threes k ++ H) =
       3::3::(threes (m+k-3) ++ H) := by
     rw [← List.append_assoc,← threes_add,show (m-1)+k=(m+k-3)+2 by omega,
       threes_succ,threes_succ]
     rfl
   rw [he] at hp
   have hf := five_lift_odd v G (threes (m+k-3) ++ H) n (m-1) _ hp
   have hall := hf.join (ih (m+k-3) (n+6) hm.2.2)
   rw [show m-1+1=m by omega] at hall
   simp only [List.length_cons,creditCharge,creditEnd,wrapperFee]
   rw [show 5+5*ks.length=5*(ks.length+1) by omega,
     show n+6+6*ks.length=n+6*(ks.length+1) by omega,
     show c+10*(m-1)+50*n+264+(d+creditCharge (m+k-3) ks+wrapperFee (n+6) ks.length)=
       c+d+(10*m+creditCharge (m+k-3) ks)+(50*n+254+wrapperFee (n+6) ks.length) by omega] at hall
   exact hall

theorem ProfileTrace.lift_of_peak {v ks G c J} (h : ProfileTrace v ks G c J)
    (m n : Nat) (hm : peakCredit ks≤m) :
    OddTrace v (5*ks.length) (threes n ++ 2::0::(threes m ++ G))
      (c+creditCharge m ks+wrapperFee n ks.length)
      (threes (n+6*ks.length) ++ 2::0::(threes (creditEnd m ks) ++ J)) :=
  h.lift m n ((creditOK_iff_peak m ks).mpr hm)

/-- Credit at the actual terminal query is positive, by the prefix guard. -/
theorem ProfileTrace.finishEven {v ks G c J} (h : ProfileTrace v ks G c J)
    (m n d : Nat) (H : List Nat) (hm : peakCredit ks≤m)
    (he : canonical v J = .live d (2::0::H)) :
    iterate v (5*ks.length+4) (threes n ++ 2::0::(threes m ++ G)) =
      .live (c+creditCharge m ks+wrapperFee n ks.length+d+
        10*(creditEnd m ks-1)+40*(n+6*ks.length)+181)
      (2::0::(threes (n+6*ks.length+3)++4::(threes (creditEnd m ks-1)++H))) := by
  have ht := (h.lift_of_peak m n hm).sound
  have hp := creditEnd_pos m ks ((creditOK_iff_peak m ks).mpr hm)
  have he' := prefixN_even v J H d (creditEnd m ks-1) he
  have hf := four_lift_even_inner v J (threes (creditEnd m ks-1)++H)
    (n+6*ks.length) (creditEnd m ks-1) _ he'
  rw [show creditEnd m ks-1+1=creditEnd m ks by omega] at hf
  rw [iterate_comp v _ _ _ _ _ ht,hf]
  simp only [addReturn]
  apply congrArg (fun z => ReturnResult.live z _)
  omega

theorem ProfileTrace.finishHalt {v ks G c J} (h : ProfileTrace v ks G c J)
    (m n d : Nat) (hm : peakCredit ks≤m)
    (he : canonical v J = .halted d) :
    iterate v (5*ks.length+4) (threes n ++ 2::0::(threes m ++ G)) =
      .halted (c+creditCharge m ks+wrapperFee n ks.length+d+
        4*(creditEnd m ks-1)+34*(n+6*ks.length)+156) := by
  have ht := (h.lift_of_peak m n hm).sound
  have hp := creditEnd_pos m ks ((creditOK_iff_peak m ks).mpr hm)
  have he' := prefixN_halt v J d (creditEnd m ks-1) he
  have hf := four_lift_halt_inner v J (n+6*ks.length) (creditEnd m ks-1) _ he'
  rw [show creditEnd m ks-1+1=creditEnd m ks by omega] at hf
  rw [iterate_comp v _ _ _ _ _ ht,hf]
  simp only [addReturn]
  congr 1 <;> omega

#print axioms peakCredit_iff_prefix
#print axioms ProfileTrace.sound
#print axioms ProfileTrace.lift_of_peak
#print axioms ProfileTrace.finishEven
#print axioms ProfileTrace.finishHalt
end BB6Coverage.Agent46Gap
