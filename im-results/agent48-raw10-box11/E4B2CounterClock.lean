import E4B2CounterMacros
import E4B2Index8Clock

namespace BB6.Agent48E4B2Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent48E4B2Index8 (value inc pop valueLt valueRepTrue allOnes incLength incVal leadingTrue incPrefix popTruePrefix popFalsePrefix notFull clockStep)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def enc (bs : List Bool) (tail : List Bool) : List Bool :=
  match bs with
  | [] => tail
  | b::rest => (if b then U else ZB)++enc rest tail

def conf (j : Nat) (bs tail : List Bool) : Z0 := a j (enc bs tail)

theorem encRep (b : Bool) (n : Nat) (bs tail : List Bool) :
    enc (List.replicate n b++bs) tail=rep (if b then U else ZB) n++enc bs tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,rep,ih,List.append_assoc]

theorem encPure (b : Bool) (n : Nat) (tail : List Bool) :
    enc (List.replicate n b) tail=rep (if b then U else ZB) n++tail := by
  simpa only [List.append_nil,enc] using encRep b n [] tail

theorem normalInc (j : Nat) (bs tail : List Bool) (hlt : value bs+1<2^bs.length) :
    ∃ t, run0 table t (conf j bs tail)=some (conf (j+1) (inc bs) tail) ∧
      t+24*pop (inc bs)=34+4*j+24*pop bs := by
  rcases leadingTrue bs with ⟨k,h⟩ | ⟨k,rest,h⟩
  · subst bs
    exact False.elim (notFull k hlt)
  · subst bs
    refine ⟨10+4*j+24*k,?_,?_⟩
    · rw [incPrefix]
      simpa only [conf,encRep,enc,ite_true,Bool.false_eq_true,ite_false,List.append_assoc] using
        normal j k (enc rest tail)
    · rw [incPrefix]
      simp only [popTruePrefix,popFalsePrefix,pop,ite_true,Bool.false_eq_true,ite_false,Nat.zero_add]
      omega

theorem fill (d j : Nat) (bs tail : List Bool)
    (hd : value bs+d+1=2^bs.length) :
    ∃ t, run0 table t (conf j bs tail)=some (conf (j+d) (List.replicate bs.length true) tail) ∧
      t+24*pop (List.replicate bs.length true)=2*d*d+32*d+4*d*j+24*pop bs := by
  induction d generalizing j bs with
  | zero =>
    have he := allOnes bs (by omega)
    refine ⟨0,?_,?_⟩
    · rw [Nat.add_zero,←he]
      rfl
    · rw [←he]
      simp
  | succ d ih =>
    have hlt : value bs+1<2^bs.length := by omega
    obtain ⟨s,hs,hcharge⟩ := normalInc j bs tail hlt
    have hd' : value (inc bs)+d+1=2^(inc bs).length := by
      rw [incVal bs hlt,incLength]
      omega
    obtain ⟨t,ht,hclock⟩ := ih (j+1) (inc bs) hd'
    rw [incLength] at ht hclock
    have hr := join0 hs ht
    rw [show j+1+d=j+(d+1) by omega] at hr
    refine ⟨s+t,hr,?_⟩
    have hc := clockStep d j 32
    omega

theorem fillExact (d j : Nat) (bs tail : List Bool) (t : Nat)
    (hd : value bs+d+1=2^bs.length)
    (hc : t+24*pop (List.replicate bs.length true)=2*d*d+32*d+4*d*j+24*pop bs) :
    run0 table t (conf j bs tail)=some (conf (j+d) (List.replicate bs.length true) tail) := by
  obtain ⟨s,hs,h⟩ := fill d j bs tail hd
  have he : s=t := by omega
  rwa [he] at hs

theorem valueRepFalse (n : Nat) : value (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,value,Bool.false_eq_true,ite_false,ih,Nat.mul_zero,Nat.add_zero]

theorem popRepTrue (n : Nat) : pop (List.replicate n true)=n := by
  have h := popTruePrefix n []
  simpa only [List.append_nil,pop,Nat.add_zero] using h

theorem popRepFalse (n : Nat) : pop (List.replicate n false)=0 := by
  have h := popFalsePrefix n []
  simpa only [List.append_nil,pop] using h

/-- Fill an arbitrary symbolic number of zero digits, without constructing
    the bit word or its exponentially many increment steps. -/
theorem fillZero (n j : Nat) (tail : List Bool) :
    ∃ t, run0 table t (a j (rep ZB n++tail))=
      some (a (j+(2^n-1)) (rep U n++tail)) ∧
      t+24*n=2*(2^n-1)*(2^n-1)+32*(2^n-1)+4*(2^n-1)*j := by
  have hp : 0<2^n := Nat.pow_pos (by decide)
  have hd : value (List.replicate n false)+(2^n-1)+1=2^(List.replicate n false).length := by
    rw [valueRepFalse,List.length_replicate]
    omega
  obtain ⟨t,hr,hc⟩ := fill (2^n-1) j (List.replicate n false) tail hd
  refine ⟨t,?_,?_⟩
  · simpa only [conf,encPure,Bool.false_eq_true,ite_false,ite_true,List.length_replicate] using hr
  · simpa only [List.length_replicate,popRepTrue,popRepFalse,Nat.mul_zero,Nat.add_zero] using hc

/-- The first marked phase starts with a single low one. -/
theorem fillOne (n j : Nat) (tail : List Bool) :
    ∃ t, run0 table t (a j (U++(rep ZB n++tail)))=
      some (a (j+(2^(n+1)-2)) (rep U (n+1)++tail)) ∧
      t+24*(n+1)=2*(2^(n+1)-2)*(2^(n+1)-2)+32*(2^(n+1)-2)+4*(2^(n+1)-2)*j+24 := by
  have hp : 0<2^n := Nat.pow_pos (by decide)
  have hp' : 2≤2^(n+1) := by rw [Nat.pow_succ]; omega
  have hd : value (true::List.replicate n false)+(2^(n+1)-2)+1=
      2^(true::List.replicate n false).length := by
    simp only [value,ite_true,valueRepFalse,Nat.mul_zero,Nat.add_zero,List.length_cons,List.length_replicate]
    omega
  obtain ⟨t,hr,hc⟩ := fill (2^(n+1)-2) j (true::List.replicate n false) tail hd
  refine ⟨t,?_,?_⟩
  · have he : enc (true::List.replicate n false) tail=U++(rep ZB n++tail) := by
      simp only [enc,ite_true,encPure,Bool.false_eq_true,ite_false]
    simpa only [conf,he,encPure,ite_true,List.length_cons,List.length_replicate] using hr
  · simpa only [List.length_cons,List.length_replicate,popRepTrue,pop,ite_true,popRepFalse,Nat.add_zero] using hc

theorem markedOverflowN (j n : Nat) (L : List Bool) (hn : 0<n) :
    run0 table (34+4*j+24*n) (a j (rep U n++(M++(ZB++L))))=
      some (a (j+1) (rep ZB (n+1)++(M++L))) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [show 34+4*j+24*(k+1)=58+4*j+24*k by omega]
    exact markedOverflow j k L

theorem markedFinalN (j n : Nat) (hn : 0<n) :
    ∃ z, run0 table (19+2*j+14*n) (a j (rep U n++(M++S)))=some z ∧
      (z.q,z.l.headD false)=(4,true) := by
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨final j k,?_,rfl⟩
    rw [show 19+2*j+14*(k+1)=33+2*j+14*k by omega]
    exact markedFinal j k

#print axioms fill
#print axioms fillZero
#print axioms fillOne
end BB6.Agent48E4B2Counter
