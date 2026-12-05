import H013Demand

namespace H013Separator
open Mode

theorem radixDemand_zero (frames : List RadixFrame) : radixDemand frames 0=0 := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
    cases f with
    | counter bs => simp [radixDemand,Nat.div_eq_of_lt (bval_bound bs),ih]
    | double => simpa [radixDemand] using ih

theorem RadixUpdate.same_length {frames frames' r} (h : RadixUpdate frames r frames') :
    frames'.length=frames.length := by
  induction h <;> simp_all

/-- Request demand is additive in time if the second segment starts at
the actual updated network, not the original counter phases. -/
theorem RadixUpdate.demand_add {frames frames' r} (h : RadixUpdate frames r frames') (s : Nat) :
    radixDemand frames (r+s)=radixDemand frames r+radixDemand frames' s := by
  induction h generalizing s with
  | nil r => simp [radixDemand]
  | @counter bs cs fr fr' r hl hv hu ih =>
    simp only [radixDemand]
    have he : (bval bs+(r+s))/2^bs.length =
        (bval bs+r)/2^bs.length+(bval cs+s)/2^cs.length := by
      rw [hl,hv]
      have hd := Nat.div_add_mod (bval bs+r) (2^bs.length)
      have hh : bval bs+(r+s) =
          ((bval bs+r)%2^bs.length+s)+2^bs.length*((bval bs+r)/2^bs.length) := by omega
      rw [hh,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_comm]
    rw [he,ih]
  | @double fr fr' r hu ih =>
    simp only [radixDemand,Nat.mul_add]
    exact ih (2*s)

/-- Transfer a pure zero run into a right run of ones; the pending right
suffix is arbitrary and untouched. -/
theorem zero_scan_count (n : Nat) (L U : List Nat) :
    Path (2*n) ⟨D,List.replicate n 0++L,U⟩ ⟨D,L,List.replicate n 1++U⟩ := by
  induction n generalizing U with
  | zero => exact Path.nil _
  | succ n ih =>
    have h : Path 2 ⟨D,0::(List.replicate n 0++L),U⟩
        ⟨D,List.replicate n 0++L,1::U⟩ :=
      .cons (k := 2) rfl (.nil _)
    have H := path_append h (ih (1::U))
    have he : List.replicate n 1++(1::U)=List.replicate (n+1) 1++U := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [he] at H
    simpa [List.replicate_succ, Nat.mul_succ,Nat.add_comm] using H

private theorem zero_pairs_replicate (n : Nat) :
    pairs 0 0 n=List.replicate (2*n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]

/-- At the maximum a counter enters its deeper layer without inspecting it.
The real pending continuation is exposed, not summarized as an oracle. -/
theorem counterBlock_enter (n : Nat) (L U : List Nat) :
    Path (19+4*n) ⟨D,counterBlock (List.replicate n true) L,U⟩
      ⟨D,L,List.replicate (2*n+3) 1++[1,0]++U⟩ := by
  let T := pairs 0 0 n++0::L
  have h : Path 13 ⟨D,1::4::T,U⟩ ⟨D,0::0::T,1::0::U⟩ :=
    .cons (k := 3) (t := ⟨B,4::T,2::U⟩) rfl
      (.cons (k := 5) (t := ⟨C,0::0::T,2::U⟩) rfl
        (.cons (k := 5) rfl (.nil _)))
  have he : 0::0::T=List.replicate (2*n+3) 0++L := by
    simp [T,zero_pairs_replicate,List.replicate_succ]
    calc
      List.replicate (2*n) 0++0::L = (List.replicate (2*n) 0++[0])++L := by simp
      _ = List.replicate (2*n+1) 0++L := by rw [List.replicate_succ']
      _ = 0::(List.replicate (2*n) 0++L) := by simp [List.replicate_succ]
  rw [he] at h
  have H := path_append h (zero_scan_count (2*n+3) L (1::0::U))
  rw [show 13+2*(2*n+3)=19+4*n by omega] at H
  simpa [counterBlock,bits_ones,T,List.append_assoc] using H

/-- After the first F child of a doubler, enter the second child. -/
theorem F12_enter (L U : List Nat) :
    Path 9 ⟨F,L,1::2::U⟩ ⟨D,L,1::1::0::U⟩ := by
  exact .cons (k := 2) (t := ⟨C,0::L,2::U⟩) rfl
    (.cons (k := 5) (t := ⟨D,0::L,1::0::U⟩) rfl
      (.cons (k := 2) rfl (.nil _)))

/-- Enter the first exceptional bottom call with its actual pending
right word. Every earlier child of the call tree is discharged by the
ordinary range theorem, so no exponential enumeration is needed. -/
theorem radix_descend_aux (n : Nat) (frames : List RadixFrame)
    (bs : List Bool) (U : List Nat) (hn : frames.length≤n)
    (hbad : 2^bs.length≤bval bs+2*radixDemand frames 1) :
    ∃ cs V K, cs.length=bs.length ∧ 2^cs.length≤bval cs+2 ∧
      bval cs%2=bval bs%2 ∧ Path K ⟨D,radixWord frames (1::bitsL bs),U⟩ ⟨D,1::bitsL cs,V⟩ := by
  induction n generalizing frames bs U with
  | zero =>
    have he : frames=[] := List.length_eq_zero_iff.mp (by omega)
    subst frames
    exact ⟨bs,U,0,rfl,by simpa [radixDemand] using hbad,rfl,Path.nil _⟩
  | succ n ih =>
    cases frames with
    | nil =>
      exact ⟨bs,U,0,rfl,by simpa [radixDemand] using hbad,rfl,Path.nil _⟩
    | cons f rest =>
      have hr : rest.length≤n := by simpa using hn
      cases f with
      | counter xs =>
        have hx := bval_bound xs
        have hp : 0<2^xs.length := Nat.pow_pos (by decide)
        by_cases hfit : bval xs+1<2^xs.length
        · simp [radixDemand,Nat.div_eq_of_lt hfit,radixDemand_zero] at hbad
          have hb := bval_bound bs
          omega
        · have hm : bval xs+1=2^xs.length := by omega
          have he : xs=List.replicate xs.length true := bval_injective_length
            (by simp) (by have H := bval_ones xs.length; omega)
          have hbad' : 2^bs.length≤bval bs+2*radixDemand rest 1 := by
            simpa [radixDemand,hm,Nat.div_self hp] using hbad
          let V := List.replicate (2*xs.length+3) 1++[1,0]++U
          obtain ⟨cs,W,K,hl,hb,hpar,hpath⟩ := ih rest bs V hr hbad'
          have henter := counterBlock_enter xs.length (radixWord rest (1::bitsL bs)) U
          have henter' : Path (19+4*xs.length)
              ⟨D,counterBlock xs (radixWord rest (1::bitsL bs)),U⟩
              ⟨D,radixWord rest (1::bitsL bs),V⟩ := by
            rw [he]
            simpa [V] using henter
          exact ⟨cs,W,_,hl,hb,hpar,path_append henter' hpath⟩
      | double =>
        let L := radixWord rest (1::bitsL bs)
        have henter : Path 5 ⟨D,1::0::L,U⟩ ⟨D,L,1::2::U⟩ := by
          simpa [pairs] using pair_scan 1 L U
        by_cases hf : bval bs+2*radixDemand rest 1<2^bs.length
        · obtain ⟨rest',cs,k,hu,hl,hv,hk,hiter⟩ :=
            radix_binary_range rest 1 bs [] (by simp [GoodWord]) hf
          simp only [List.append_nil] at hiter
          have hgood : GoodWord (1::bitsL bs) :=
            good_append (L := [1]) (by simp [GoodWord,allowed]) (bits_good bs)
          have hrun := (hiter.one.sound (inv_D _ (radix_good rest hgood)) (1::2::U)).2
          let M := radixWord rest' (1::bitsL cs)
          have hp : Path k ⟨D,L,1::2::U⟩ ⟨F,M,1::2::U⟩ := by
            simpa [L,M,offer,frame] using hrun
          have hs := hu.demand_add 1
          have hb' : 2^cs.length≤bval cs+2*radixDemand rest' 1 := by
            rw [hl,hv]
            change 2^bs.length≤bval bs+2*radixDemand rest (2*1) at hbad
            rw [show 2*1=1+1 by decide,hs] at hbad
            omega
          have hr' : rest'.length≤n := by rw [hu.same_length]; exact hr
          obtain ⟨ds,W,K,hd,hb,hpar,hpath⟩ := ih rest' cs (1::1::0::U) hr' hb'
          have H := path_append (path_append (path_append henter hp) (F12_enter M U)) hpath
          exact ⟨ds,W,_,by omega,hb,by omega,H⟩
        · obtain ⟨cs,V,K,hl,hb,hpar,hpath⟩ := ih rest bs (1::2::U) hr (by omega)
          exact ⟨cs,V,_,hl,hb,hpar,path_append henter hpath⟩

theorem radix_descend (frames : List RadixFrame) (bs : List Bool) (U : List Nat)
    (hbad : 2^bs.length≤bval bs+2*radixDemand frames 1) :
    ∃ cs V K, cs.length=bs.length ∧ 2^cs.length≤bval cs+2 ∧
      bval cs%2=bval bs%2 ∧ Path K ⟨D,radixWord frames (1::bitsL bs),U⟩ ⟨D,1::bitsL cs,V⟩ :=
  radix_descend_aux frames.length frames bs U (Nat.le_refl _) hbad

/-- Starting with the entire arbitrary-depth network, take the maximal
ordinary F prefix and then descend into the next exceptional call.
The supplied right suffix is never discarded. This explicitly reaches
the bottom exception, rather than merely showing a failed bound. -/
theorem radix_locate_exception (frames : List RadixFrame) (bs : List Bool)
    (U : List Nat) :
    let r := radixSafeLimit frames bs
    ∃ frames' cs k ds V K,
      RadixUpdate frames r frames' ∧ cs.length=bs.length ∧
      bval cs=bval bs+2*radixDemand frames r ∧
      FIter r k (radixWord frames (1::bitsL bs)) (radixWord frames' (1::bitsL cs)) ∧
      ds.length=bs.length ∧ 2^ds.length≤bval ds+2 ∧
      bval ds%2=bval bs%2 ∧ Path K ⟨D,radixWord frames' (1::bitsL cs),U⟩ ⟨D,1::bitsL ds,V⟩ := by
  intro r
  have hf := (radixSafeLimit_iff frames bs r).2 (Nat.le_refl r)
  obtain ⟨frames',cs,k,hu,hl,hv,hk,hiter⟩ :=
    radix_binary_range frames r bs [] (by simp [GoodWord]) hf
  simp only [List.append_nil] at hiter
  have hbad : 2^bs.length≤bval bs+2*radixDemand frames (r+1) := by
    have H := radixSafeLimit_iff frames bs (r+1)
    change bval bs+2*radixDemand frames (r+1)<2^bs.length ↔ r+1≤r at H
    omega
  have hb' : 2^cs.length≤bval cs+2*radixDemand frames' 1 := by
    rw [hu.demand_add 1] at hbad
    rw [hl,hv]
    omega
  obtain ⟨ds,V,K,hd,hb,hpar,hpath⟩ := radix_descend frames' cs U hb'
  exact ⟨frames',cs,k,ds,V,K,hu,hl,hv,hiter,by omega,hb,by omega,hpath⟩

/-- For even nonempty binary bottoms, the exception is the actual C0
frontier with a newly prepended zero bit. -/
theorem radix_even_exception (frames : List RadixFrame) (bs : List Bool)
    (U : List Nat) (hpos : 0<bs.length) (heven : bval bs%2=0)
    (hbad : 2^bs.length≤bval bs+2*radixDemand frames 1) :
    ∃ V K, Path K ⟨D,radixWord frames (1::bitsL bs),U⟩
      ⟨C,List.replicate (bs.length+1) 4,0::V⟩ := by
  obtain ⟨cs,V,K,hl,hb,hpar,hpath⟩ := radix_descend frames bs U hbad
  cases cs with
  | nil => simp at hl; omega
  | cons b tail =>
    cases b with
    | true => simp [bval] at hpar; omega
    | false =>
      have hlt := bval_bound tail
      have hmax : bval tail+1=2^tail.length := by
        simp [bval,Nat.pow_succ] at hb
        omega
      have ht : tail=List.replicate tail.length true := bval_injective_length
        (by simp) (by have H := bval_ones tail.length; omega)
      have hg := good_append (L := [1]) (by simp [GoodWord,allowed]) (bits_good (false::tail))
      have H : OpenRun (30+10*tail.length) ⟨D,1::bitsL (false::tail),[]⟩
          ⟨C,List.replicate (tail.length+2) 4,[0]⟩ := by
        have H := even_overflow tail.length
        have he : bitsL (false::tail)=4::pairs 0 0 tail.length := by
          change 4::bitsL tail = _
          have hbits := congrArg bitsL ht
          rw [bits_ones] at hbits
          rw [hbits]
        simpa [he] using H
      have hp := (H.sound (inv_D _ hg) V).2
      have hlen : tail.length+2=bs.length+1 := by simp at hl; omega
      rw [hlen] at hp
      exact ⟨V,_,path_append hpath (by simpa [offer,frame] using hp)⟩

#print axioms RadixUpdate.demand_add
#print axioms radix_descend
#print axioms radix_locate_exception
#print axioms radix_even_exception
end H013Separator
