import F421BulkKSeed
import F421StrictCarry

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard F421BulkProfile
open F421DrainPlan (Row)

/-- A reversed marked bulk prefix supports any strict carry smaller than
    its positional width; the higher continuation receives the quotient. -/
theorem bulkCarryGood (B k : Nat) (xs : List PC) (tail : List Row) (hB : 1≤B)
    (hb : bulk 14 7 B xs) (hk : k<B*2^xs.length)
    (ht : F421StrictCarryPlan.good (k/2^xs.length) tail) :
    F421StrictCarryPlan.good k (MergedDrain.rows true (dec xs).reverse++tail) := by
  induction xs generalizing B tail with
  | nil => simpa [dec,MergedDrain.rows] using ht
  | cons c cs ih =>
    have hpow : 2^cs.length>0 := Nat.pow_pos (by decide)
    have hk' : k<(2*B)*2^cs.length := by simpa only [List.length_cons,Nat.pow_succ,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl] using hk
    have hv : k/2^cs.length<2*B := (Nat.div_lt_iff_lt_mul hpow).2 hk'
    have htail : F421StrictCarryPlan.good (k/2^cs.length) (⟨c.p-1,c.q,true⟩::tail) := by
      refine ⟨by change k/2^cs.length<c.p-1; have := hb.1; omega,by change 2≤c.q; have := hb.2.1; omega,?_⟩
      change F421StrictCarryPlan.good (k/2^cs.length-(k/2^cs.length+1)/2) tail
      have hdiv (v : Nat) : v-(v+1)/2=v/2 := by omega
      rw [hdiv,Nat.div_div_eq_div_mul]
      simpa only [List.length_cons,Nat.pow_succ] using ht
    have hi := ih (2*B) (⟨c.p-1,c.q,true⟩::tail) (by omega) hb.2.2 hk' htail
    simpa only [dec,List.map_cons,List.reverse_cons,MergedDrain.rows,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,MergedDrain.toRow] using hi

theorem bulkCarryZero (k : Nat) (xs : List PC) (hb : bulk 14 7 1 xs) (hk : k<2^xs.length) :
    F421StrictCarryPlan.good k (MergedDrain.rows true (dec xs).reverse) := by
  have ht : F421StrictCarryPlan.good (k/2^xs.length) [] := by
    exact Nat.div_eq_of_lt hk
  simpa only [List.append_nil] using bulkCarryGood 1 k xs [] (by decide) hb (by simpa using hk) ht

def collapseRows (ks : List PC) (t M : Nat) : List Row :=
  [⟨36*M-1,36*M-1,true⟩,⟨18*M-1,64*M-3,true⟩,⟨M-2,t+3*M,true⟩]++MergedDrain.rows true (dec ks).reverse

theorem collapseGood (ks : List PC) (t : Nat) (hM : 4≤2^ks.length) (ht : 6*2^ks.length-1≤t) (hb : bulk 14 7 1 ks) :
    F421StrictCarryPlan.good (4*2^ks.length-9) (collapseRows ks t (2^ks.length)) := by
  let M := 2^ks.length
  have h1 : 4*M-9-(4*M-9+1)/2=2*M-5 := by omega
  have h2 : 2*M-5-(2*M-5+1)/2=M-3 := by omega
  have h3 : M-3-(M-3+1)/2<M := by omega
  have h := bulkCarryZero (M-3-(M-3+1)/2) ks hb h3
  change F421StrictCarryPlan.good (4*M-9) (collapseRows ks t M)
  simp only [collapseRows,List.cons_append,List.nil_append,F421StrictCarryPlan.good,F421StrictCarryPlan.borrows,F421StrictCarryPlan.hits,F421DrainPlan.bit,ite_true,h1,h2]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,h⟩

theorem collapseMarkReach (ks : List PC) (t y z r : Nat) (U : List Bool) (hM : 4≤2^ks.length)
    (ht : 6*2^ks.length-1≤t) (hb : bulk 14 7 1 ks) (hy : 2≤y) (hz : 1≤z) :
    let M := 2^ks.length
    let cs := ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩]
    reaches (1+(4*M-9)) (rep P (16*M-1)++rep Q (16*M-1)++pw false cs++P++rep Q y++rep P z++Z++rep Q r++U)
      (rep P (16*M-1+2+2*(4*M-9))++rep Q (16*M-1+1+(4*M-9))++GeneralDrain.nearWord (F421StrictCarryPlan.finish (4*M-9) (collapseRows ks t M))++Z++rep Q y++rep P (z-1)++rep Q (r+1)++U) := by
  let M := 2^ks.length
  let cs := ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩]
  have hv : valid cs := by
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact validOf ks (fun d hd=>Nat.le_trans (by decide) (bulkLower 14 7 1 ks (by decide) hb d hd)) 7 1 (bulkQ 14 7 1 7 ks (by decide) hb) d hd
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact ⟨by change 1≤M-1; omega,by change 2≤t+3*M; omega⟩
      · exact ⟨by change 1≤18*M; omega,by change 2≤64*M-3; omega⟩
      · exact ⟨by change 1≤36*M; omega,by change 2≤36*M-1; omega⟩
  have h1 := carryFirstMarked (16*M-1) (16*M-1) y z r cs U (by omega) hy hz hv
  have he : pw true (dec cs)=GeneralDrain.nearWord (collapseRows ks t M) := by
    rw [←nearRev]
    change GeneralDrain.nearWord (MergedDrain.rows true (dec cs).reverse)=_
    have hrow : MergedDrain.rows true (dec cs).reverse=collapseRows ks t M := by
      simp only [cs,decAppend,List.reverse_append,MergedDrain.rows,List.map_append,collapseRows,dec,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,MergedDrain.toRow]
      rw [show M-1-1=M-2 by omega]
    rw [hrow]
  rw [he] at h1
  have h2 := BB6Coverage.Agent41F421.StrictCarry.strictCarry (4*M-9) (16*M-1+2) (16*M-1+1) (collapseRows ks t M)
    (Z++rep Q y++rep P (z-1)++rep Q (r+1)++U) (by omega) (collapseGood ks t hM ht hb)
  have h2' : reaches (4*M-9) _ _ := h2
  simp only [List.append_assoc] at h1 h2' ⊢
  exact reachesTrans h1 h2'

#print axioms collapseMarkReach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421BulkProfile
open Regular (P Q)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def collapseTail : List Bool := rep P 24574++rep Q 548864++afterITail

def lword (ks : List PC) (t M : Nat) : List Bool :=
  rep P (16*M-1+2+2*(4*M-9))++rep Q (16*M-1+1+(4*M-9))++
  GeneralDrain.nearWord (F421StrictCarryPlan.finish (4*M-9) (collapseRows ks t M))++Regular.Z++rep Q 229370++rep P 49148++rep Q 835585++collapseTail

theorem kwordExpanded (ks : List PC) (t M : Nat) : kword ks t M=
    rep P (16*M-1)++rep Q (16*M-1)++pw false (ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩])++P++rep Q 229370++rep P 49149++Regular.Z++rep Q 835584++collapseTail := by
  unfold kword kTail collapseTail
  simp only [List.append_assoc]

attribute [local irreducible] fBound kword collapseTail collapseRows F421StrictCarryPlan.finish

theorem blankPostSecondaryL (m : Machine) (hm : compatible table m) :
    ∃ ks t n pos, ks.length=8215 ∧ bulk 14 7 1 ks ∧ 6*2^ks.length-1≤t ∧
      fBound+24*2^ks.length+4*2^ks.length+12*2^ks.length+(1+(4*2^ks.length-9))≤n ∧ run m n blank=some (embed ⟨3,pos,lword ks t (2^ks.length),[true]⟩) := by
  obtain ⟨ks,t,n,pos,hl,hbulk,ht,hn,hr⟩ := blankPostSecondaryK m hm
  let M := 2^ks.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤ks.length by omega)
  rw [kwordExpanded] at hr
  have h := collapseMarkReach ks t 229370 49149 835584 collapseTail hM ht hbulk (by decide) (by decide)
  have h' : reaches (1+(4*M-9))
    (rep P (16*M-1)++rep Q (16*M-1)++pw false (ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩])++P++rep Q 229370++rep P 49149++Regular.Z++rep Q 835584++collapseTail)
    (lword ks t M) := by
    unfold lword
    simpa only [show 49149-1=49148 by decide,show 835584+1=835585 by decide] using h
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (1+(4*M-9)) pos _ _ hr h'
  exact ⟨ks,t,k,p,hl,hbulk,ht,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

#print axioms blankPostSecondaryL
end BB6Coverage.Agent41F421.Compressed
