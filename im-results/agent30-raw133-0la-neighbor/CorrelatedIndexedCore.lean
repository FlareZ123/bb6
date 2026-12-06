import CorrelatedBlankCore

namespace BB6.CorrelatedIndexed
open BB6.CorrelatedSection BB6.CorrelatedBlank BB6.CorrelatedMacro
set_option maxHeartbeats 0

def indexedCert {n : Nat} (pre dead : Fin n → Bool)
    (rows : Fin n → List (Fin n)) : Cert n :=
  ⟨pre, dead, fun q r => dead q || (q == r) || (rows q).contains r⟩

def rowOK {n : Nat} (d : DFA n) (c : Cert n)
    (rows : Fin n → List (Fin n)) (q : Fin n) : Bool :=
  (rows q).all (fun r => pairCheck d c (q,r))

theorem indexed_goodOK {n : Nat} (d : DFA n) (pre dead : Fin n → Bool)
    (rows : Fin n → List (Fin n))
    (hd : deadOK d (indexedCert pre dead rows) = true)
    (hs : (List.finRange n).all (rowOK d (indexedCert pre dead rows) rows) = true) :
    goodOK d (indexedCert pre dead rows) = true := by
  let c := indexedCert pre dead rows
  change goodOK d c = true
  unfold goodOK
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro r hr
  by_cases hg : c.good q r = true
  · have hpair : pairCheck d c (q,r) = true := by
      by_cases hdead : dead q = true
      · have hh := List.all_eq_true.mp hd q hq
        have hrow : (!terminal d q && both (fun b => dead (d.next q (bit b)))) = true := by
          simpa [indexedCert,hdead] using hh
        obtain ⟨ht,hb⟩ := Bool.and_eq_true_iff.mp hrow
        have hc : both (fun b => c.good (d.next q (bit b)) (d.next r (bit b))) = true := by
          have h0 := both_true hb false
          have h1 := both_true hb true
          simp [both,c,indexedCert,h0,h1]
        simpa [pairCheck,ht,hc]
      · by_cases he : q = r
        · subst r
          simp [pairCheck,both,c,indexedCert]
        · have hm : (rows q).contains r = true := by
            simpa [c,indexedCert,Bool.eq_false_iff.mpr hdead,he] using hg
          exact List.all_eq_true.mp (List.all_eq_true.mp hs q hq) r (List.contains_iff_mem.mp hm)
    simpa [pairCheck,hg] using hpair
  · simp [Bool.eq_false_iff.mpr hg]

def prefixCover {n : Nat} (c : Cert n) (qs : List (Fin n)) : Bool :=
  (List.finRange n).all (fun q => !c.pre q || qs.contains q)

theorem macroOK_of_prefix {n : Nat} (d : DFA n) (c : Cert n)
    (qs : List (Fin n)) (h : prefixCover c qs = true) (m : Macro)
    (hm : qs.all (macroAt d c m) = true) : macroOK d c m = true := by
  unfold macroOK
  apply List.all_eq_true.mpr
  intro q hq
  by_cases hp : c.pre q = true
  · have hmem : qs.contains q = true := by
      simpa [hp] using List.all_eq_true.mp h q hq
    have hh := List.all_eq_true.mp hm q (List.contains_iff_mem.mp hmem)
    simp [hp,hh]
  · simp [Bool.eq_false_iff.mpr hp]

theorem macrosOK_of_prefix {n : Nat} (d : DFA n) (c : Cert n)
    (qs : List (Fin n)) (h : prefixCover c qs = true) (ms : List Macro)
    (hm : ms.all (fun m => qs.all (macroAt d c m)) = true) :
    ms.all (macroOK d c) = true := by
  apply List.all_eq_true.mpr
  intro m hm'
  exact macroOK_of_prefix d c qs h m (List.all_eq_true.mp hm m hm')

#print axioms indexed_goodOK
#print axioms macrosOK_of_prefix
end BB6.CorrelatedIndexed
