import BB429PrefixSeparationSource

namespace BB429.DoubleResonance

private theorem value_div_four (b : Bool) (bs : List Bool) :
    value (b::bs)/4=value bs := by cases b <;> simp [value] <;> omega

private theorem value_digit (ds : List Bool) (r : Nat) : (value ds / 4^r)%4≤1 := by
  induction r generalizing ds with
  | zero => cases ds with
    | nil => simp [value]
    | cons b bs => cases b <;> simp [value] <;> omega
  | succ r ih => cases ds with
    | nil => simp [value]
    | cons b bs =>
      have h := ih bs
      rw [Int.pow_succ,Int.mul_comm (4^r) 4,←Int.ediv_ediv_of_nonneg (by decide : (0:Int)≤4),value_div_four]
      exact h

/-- Checking any finite number of low digits is necessary for a Cantor word. -/
def cantorLow : Nat → Int → Bool
  | 0, _ => true
  | n+1, x => decide (x%4≤1) && cantorLow n (x/4)

theorem cantorLow_sound (n : Nat) (ds : List Bool) : cantorLow n (value ds)=true := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih =>
    cases ds with
    | nil => simp [cantorLow,value]; exact ih []
    | cons b bs =>
      simp only [cantorLow,Bool.and_eq_true,decide_eq_true_eq,value_div_four]
      constructor
      · cases b <;> simp [value] <;> omega
      · exact ih bs

/-- State for a low-prefix scan; the numerator needs only these five fields. -/
structure ScanState where
  len : Nat
  power : Int
  b : Int
  m : Int
  p : Int
  deriving Repr

def scanState (ds : List Bool) : ScanState :=
  ⟨ds.length,4^ds.length,value ds,count 0 ds,lowSum 0 0 ds⟩

def scanExtend (s : ScanState) (bit : Bool) : ScanState :=
  if bit then
    let mm := s.m+weight s.len
    ⟨s.len+1,4*s.power,s.b+s.power,mm,s.p+s.power*(secondCost s.len+12*mm)⟩
  else ⟨s.len+1,4*s.power,s.b,s.m,s.p⟩

theorem scanExtend_eq (ds : List Bool) (b : Bool) :
    scanExtend (scanState ds) b=scanState (ds++[b]) := by
  cases b <;> simp [scanExtend,scanState,value_snoc,count_snoc,lowSum_snoc,Int.pow_succ] <;> grind +ring

def scanF (c N Q M : Int) (s : ScanState) : Int :=
  numerator c (ell c N Q M) s.b s.p

theorem scanF_eq (c N Q M : Int) (ds : List Bool) :
    scanF c N Q M (scanState ds)=numList c N Q M ds := rfl

/-- Only the most recently forced third-word digit must be checked. -/
def scanPrefixOK (c N Q M inv : Int) (s : ScanState) : Bool :=
  if s.len≤1 then true else
    decide (((scanF c N Q M s/8)*inv / (s.power/16))%4≤1)

/-- The exact scale and numerator equations imply this leaf test. -/
def scanLeafPossible (c N Q M : Int) (digitFuel : Nat) (s : ScanState) : Bool :=
  let scale := 27*s.b-9*c*c+2*Q
  let F := scanF c N Q M s
  decide (12*c≤scale ∧ scale%(12*c)=0 ∧ 0≤F ∧ F%(216*c)=0) &&
    cantorLow digitFuel (F/(216*c))

theorem scanLeaf_sound (c N Q M m : Int) (digitFuel : Nat) (ds D : List Bool)
    (hc : 0<c) (hm : 1≤m)
    (hscale : 27*value ds=12*c*m+9*c*c-2*Q)
    (hF : numList c N Q M ds=216*c*value D) :
    scanLeafPossible c N Q M digitFuel (scanState ds)=true := by
  have h12 : 0<12*c := by omega
  have h216 : 0<216*c := by omega
  have hscale' : 27*value ds-9*c*c+2*Q=12*c*m := by omega
  have hval := (value_range D).1
  have hsc := Int.mul_le_mul_of_nonneg_left hm (show 0≤12*c by omega)
  have hF0 := Int.mul_nonneg (show 0≤216*c by omega) hval
  simp only [scanLeafPossible,scanState,scanF,numerator,ell] at hF ⊢
  change (decide (12*c≤27*value ds-9*c*c+2*Q ∧ (27*value ds-9*c*c+2*Q)%(12*c)=0 ∧ 0≤numList c N Q M ds ∧ numList c N Q M ds%(216*c)=0) && cantorLow digitFuel (numList c N Q M ds/(216*c)))=true
  change numList c N Q M ds=216*c*value D at hF
  rw [hscale',hF,Int.mul_emod_right,Int.mul_emod_right]
  rw [Int.ediv_eq_of_eq_mul_right (by omega : 216*c≠0) rfl]
  simp only [Bool.and_eq_true,decide_eq_true_eq,cantorLow_sound]
  exact ⟨⟨by grind +ring,trivial,hF0,trivial⟩,trivial⟩

/-- Exhaustion of the bounded low-prefix tree with sound early count pruning.
    True means every candidate was rejected. -/
def scanReject (c N Q M inv : Int) (digitFuel : Nat) : Nat → ScanState → Bool
  | 0, s => if !scanPrefixOK c N Q M inv s then true else
      if s.m=M then !scanLeafPossible c N Q M digitFuel s else true
  | n+1, s => if !scanPrefixOK c N Q M inv s then true else
      if s.m>M ∨ M>s.m+2*((n:Int)+1) then true else
      if s.m=M then !scanLeafPossible c N Q M digitFuel s else
      scanReject c N Q M inv digitFuel n (scanExtend s false) &&
      scanReject c N Q M inv digitFuel n (scanExtend s true)

private theorem count_append_scan (r : Nat) (xs ys : List Bool) :
    count r (xs++ys)=count r xs+count (r+xs.length) ys := by
  induction xs generalizing r with
  | nil => simp [count]
  | cons b bs ih =>
    simp [count,ih]
    rw [show r+1+bs.length=r+(bs.length+1) by omega]
    omega

private theorem lowSum_append_scan (r : Nat) (a : Int) (xs ys : List Bool) :
    lowSum r a (xs++ys)=lowSum r a xs+4^xs.length*lowSum (r+xs.length) (a+count r xs) ys := by
  induction xs generalizing r a with
  | nil => simp [lowSum,count]
  | cons b bs ih =>
    cases b <;> simp [lowSum,count,ih,Int.pow_succ] <;>
      rw [show r+1+bs.length=r+(bs.length+1) by omega] <;>
      (try rw [show a+weight r+count (r+1) bs=a+(weight r+count (r+1) bs) by omega]) <;>
      grind +ring

private theorem count_nonneg_scan (r : Nat) (ds : List Bool) : 0≤count r ds :=
  (count_of_value_lt_power ds r ds.length (value_range ds).2).1

private theorem zero_count_value (r : Nat) (ds : List Bool) (h : count r ds=0) : value ds=0 := by
  induction ds generalizing r with
  | nil => simp [value]
  | cons b bs ih =>
    have hpos := count_nonneg_scan (r+1) bs
    cases b
    · simp [count] at h
      simp [value,ih (r+1) h]
    · simp [count,weight] at h
      split at h <;> omega

private theorem zero_value_lowSum (r : Nat) (a : Int) (ds : List Bool) (h : value ds=0) : lowSum r a ds=0 := by
  induction ds generalizing r a with
  | nil => rfl
  | cons b bs ih =>
    have hv := (value_range bs).1
    cases b
    · simp [value] at h
      simp [lowSum,ih (r+1) a (by omega)]
    · simp [value] at h; omega

private theorem prefix_same_of_zero_count (xs ys : List Bool) (h : count (xs.length) ys=0) :
    value (xs++ys)=value xs ∧ ∀ c N Q M : Int, numList c N Q M (xs++ys)=numList c N Q M xs := by
  have hv := zero_count_value xs.length ys h
  have hvalue : value (xs++ys)=value xs := by simp [value_append,hv]
  refine ⟨hvalue,?_⟩
  intro c N Q M
  simp only [numList,hvalue,lowSum_append_scan,Nat.zero_add,Int.zero_add]
  rw [zero_value_lowSum xs.length (count 0 xs) ys hv]
  simp

private theorem digit_residue (x : Int) (r : Nat) :
    (x/4^r)%4=(x%4^(r+1)/4^r)%4 := by
  let P : Int := 4^r
  have hp : 0<P := Int.pow_pos (by decide)
  rw [Int.pow_succ]
  change (x/P)%4=(x%(P*4)/P)%4
  have he : x = x%(P*4)+P*(4*(x/(P*4))) := by
    rw [Int.emod_def]
    grind +ring
  calc
    _ = ((x%(P*4)+P*(4*(x/(P*4))))/P)%4 := congrArg (fun z : Int => (z/P)%4) he
    _ = (x%(P*4)/P+4*(x/(P*4)))%4 := by rw [Int.add_mul_ediv_left _ _ (by omega)]
    _ = _ := by omega

/-- The modular prefix identity of TripleFilter entails the fast digit test. -/
theorem scanPrefix_of_forced (c N Q M inv : Int) (ds D : List Bool)
    (h : ((numList c N Q M ds/8)*inv)%4^(ds.length-1)=value D) :
    scanPrefixOK c N Q M inv (scanState ds)=true := by
  unfold scanPrefixOK
  by_cases hlen : ds.length≤1
  · simp [scanState,hlen]
  · simp only [scanState,hlen,ite_false,decide_eq_true_eq]
    apply decide_eq_true
    change (((numList c N Q M ds/8)*inv)/(4^ds.length/16))%4≤1
    have hp : (4:Int)^ds.length/16=4^(ds.length-2) := by
      rw [show ds.length=ds.length-2+2 by omega,Int.pow_add]
      have he : (4:Int)^2=16 := rfl
      rw [he]
      exact Int.ediv_eq_of_eq_mul_left (by decide) rfl
    rw [hp,digit_residue,show ds.length-2+1=ds.length-1 by omega,h]
    exact value_digit D (ds.length-2)

/-- If a valid completion exists within the significant-digit budget, the
    scan must preserve it. High zero padding does not consume the budget.
    hprefix is supplied by TripleFilter.prefix_necessary in the source wrapper. -/
theorem scanReject_not (c N Q M inv m : Int) (digitFuel limit n : Nat)
    (ds ts D : List Bool) (hc : 0<c) (hm : 1≤m)
    (hp : ∃ tail, ds=true::tail) (hlim : ds.length+n≤limit)
    (ht : value ts<4^n)
    (hM : count 0 (ds++ts)=M)
    (hscale : 27*value (ds++ts)=12*c*m+9*c*c-2*Q)
    (hF : numList c N Q M (ds++ts)=216*c*value D)
    (hprefix : ∀ (p s : List Bool), (∃ tail, p=true::tail) → p.length≤limit →
      numList c N Q M (p++s)=216*c*value D → scanPrefixOK c N Q M inv (scanState p)=true) :
    scanReject c N Q M inv digitFuel n (scanState ds)=false := by
  induction n generalizing ds ts with
  | zero =>
    have hcnt := count_of_value_lt_power ts ds.length 0 ht
    have hz : count ds.length ts=0 := by omega
    have hcnt' := count_append_scan 0 ds ts
    simp only [Nat.zero_add] at hcnt'
    have hM' : count 0 ds=M := by omega
    obtain ⟨hv,hnum⟩ := prefix_same_of_zero_count ds ts hz
    rw [hv] at hscale
    rw [hnum c N Q M] at hF
    have hleaf := scanLeaf_sound c N Q M m digitFuel ds D hc hm hscale hF
    have hpref := hprefix ds ts hp (by omega) (by rw [hnum c N Q M]; exact hF)
    simp only [scanReject,hpref,Bool.not_true]
    rw [if_pos (show (scanState ds).m=M from hM'),hleaf]
    rfl
  | succ n ih =>
    have hcnt := count_of_value_lt_power ts ds.length (n+1) ht
    have hcnt' := count_append_scan 0 ds ts
    simp only [Nat.zero_add] at hcnt'
    have hMlo : count 0 ds≤M := by omega
    have hMhi : M≤count 0 ds+2*((n:Int)+1) := by omega
    have hpref := hprefix ds ts hp (by omega) hF
    simp only [scanReject,hpref,Bool.not_true,ite_false]
    have hprune : ¬((scanState ds).m>M ∨ M>(scanState ds).m+2*((n:Int)+1)) := by
      change ¬(count 0 ds>M ∨ M>count 0 ds+2*((n:Int)+1)); omega
    rw [if_neg hprune]
    by_cases he : count 0 ds=M
    · have hz : count ds.length ts=0 := by omega
      obtain ⟨hv,hnum⟩ := prefix_same_of_zero_count ds ts hz
      rw [hv] at hscale
      rw [hnum c N Q M] at hF
      have hleaf := scanLeaf_sound c N Q M m digitFuel ds D hc hm hscale hF
      rw [if_pos (show (scanState ds).m=M from he),hleaf]
      rfl
    · rw [if_neg (show ¬(scanState ds).m=M from he)]
      cases ts with
      | nil => simp at hM; contradiction
      | cons b rest =>
        have ht' : value rest<4^n := by
          rw [Int.pow_succ] at ht
          cases b <;> simp [value] at ht <;> omega
        have hEq : ds++(b::rest)=(ds++[b])++rest := by simp
        rw [hEq] at hM hscale hF
        have hp' : ∃ tail, ds++[b]=true::tail := by
          obtain ⟨tail,hds⟩ := hp
          exact ⟨tail++[b],by simp [hds]⟩
        have hlim' : (ds++[b]).length+n≤limit := by simp; omega
        have hrec := ih (ds++[b]) rest hp' hlim' ht' hM hscale hF
        rw [←scanExtend_eq] at hrec
        cases b
        · rw [hrec]; rfl
        · rw [hrec]; simp

private theorem prefix_inv_down (c inv : Int) (p limit : Nat) (hp : p≤limit)
    (h : (27*c*inv)%4^(limit-1)=1%4^(limit-1)) :
    (27*c*inv)%4^(p-1)=1%4^(p-1) := by
  have hd : (4:Int)^(p-1) ∣ 4^(limit-1) := by
    refine ⟨4^(limit-1-(p-1)),?_⟩
    rw [←Int.pow_add]
    congr 1
    omega
  have he := congrArg (fun z : Int => z%4^(p-1)) h
  simpa only [Int.emod_emod_of_dvd _ hd] using he

/-- Test all possible total weighted counts for a bounded significant word. -/
def scanAll (c N Q inv : Int) (limit digitFuel : Nat) : Bool :=
  (List.range (2*limit+1)).all fun M => scanReject c N Q (M:Int) inv digitFuel (limit-1) (scanState [true])

/-- Fully source-arithmetic sound finite checker: an accepted scan rules out
    a third Cantor word for any second word below 4^limit satisfying the
    physical positive-scale equation. The list may have arbitrary padding. -/
theorem scanAll_no_third (c N Q inv m : Int) (limit digitFuel : Nat) (bs D : List Bool)
    (hc : 0<c) (hc4 : c%4=1) (hQ : Q%4=N%4) (hm : 1≤m)
    (hB : value bs%4=1) (hbound : value bs<4^limit)
    (hinv : (27*c*inv)%4^(limit-1)=1%4^(limit-1))
    (hscale : 27*value bs=12*c*m+9*c*c-2*Q)
    (hcheck : scanAll c N Q inv limit digitFuel=true) :
    numList c N Q (count 0 bs) bs≠216*c*value D := by
  intro hF
  have hcnt := count_of_value_lt_power bs 0 limit hbound
  let M := count 0 bs
  have hM0 : 0≤M := hcnt.1
  have hM2 : M≤2*(limit:Int) := hcnt.2
  let k := M.toNat
  have hk : (k:Int)=M := Int.toNat_of_nonneg hM0
  have hklt : k<2*limit+1 := by omega
  have hscan := (List.all_eq_true.mp hcheck) k (List.mem_range.mpr hklt)
  change scanReject c N Q (k:Int) inv digitFuel (limit-1) (scanState [true])=true at hscan
  rw [hk] at hscan
  have hp : ∃ tail, bs=true::tail := by
    cases bs with
    | nil => simp [value] at hB
    | cons b tail =>
      cases b
      · simp [value] at hB
      · exact ⟨tail,rfl⟩
  obtain ⟨tail,htail⟩ := hp
  have hL : 1≤limit := by
    cases limit with
    | zero => rw [htail] at hbound; simp [value] at hbound; have hv := (value_range tail).1; omega
    | succ l => omega
  have ht : value tail<4^(limit-1) := by
    rw [htail,show limit=limit-1+1 by omega,Int.pow_succ] at hbound
    simp [value] at hbound
    have hl : limit-1+1-1=limit-1 := by omega
    omega
  have hP : ∀ p s : List Bool, (∃ rest, p=true::rest) → p.length≤limit →
      numList c N Q M (p++s)=216*c*value D → scanPrefixOK c N Q M inv (scanState p)=true := by
    intro p s hp hpl hf
    have hp4 : value p%4=1 := by obtain ⟨rest,hr⟩ := hp; rw [hr]; exact prefix_head_mod_four rest
    have hlen : 1≤p.length := by obtain ⟨rest,hr⟩ := hp; simp [hr]
    have hi := prefix_inv_down c inv p.length limit hpl hinv
    have hforced := prefix_necessary c N Q M inv p s D hc4 hp4 hQ hlen hi hf
    exact scanPrefix_of_forced c N Q M inv p (D.take (p.length-1)) hforced
  have he := scanReject_not c N Q M inv m digitFuel limit (limit-1) [true] tail D hc hm
    ⟨[],rfl⟩ (by simp; omega) ht (by change count 0 (true::tail)=M; rw [←htail])
    (by change 27*value (true::tail)=12*c*m+9*c*c-2*Q; rw [←htail]; exact hscale)
    (by change numList c N Q M (true::tail)=216*c*value D; rw [←htail]; exact hF) hP
  rw [he] at hscan
  contradiction

#print axioms scanPrefix_of_forced
#print axioms scanReject_not
#print axioms scanAll_no_third
end BB429.DoubleResonance
