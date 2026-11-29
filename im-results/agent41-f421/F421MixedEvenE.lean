import F421PostSecondary

namespace BB6Coverage.Agent41F421.Regular
open BB6Coverage Agent31Pump

/-- In the opposite phase from principalOddD, the bridge consumes the
    dangling bit and the twisted tail uses odd rather than even pairs. -/
theorem evenBridgeStream (q : Nat) : [true]++outs (bridgeBlocks q)=
    fwords (.o1::List.replicate (q+1) .o0) := by
  rw [bridgeStream,fwordsZ1]
  simp only [fwords,fwordsO0]
  have hh : [true]++rep P (q+1)++[true]=R++rep Q (q+1) := by
    rw [show q+1=1+q by omega,repAdd,←List.append_assoc [true]]
    simp only [rep,List.append_nil,List.append_assoc]
    have he : [true]++P=R++[false] := rfl
    rw [←List.append_assoc [true],he,List.append_assoc]
    rw [←List.append_assoc [false],rotateQ]
    simp only [List.append_assoc]
    change R++rep Q q++Q=R++rep Q (1+q)
    rw [List.append_assoc R]; congr 1
    change rep Q q++rep Q 1=rep Q (1+q)
    rw [←repAdd,Nat.add_comm q 1]
  simpa only [Pair.word,List.reverse_cons,List.reverse_nil,List.nil_append,R,List.cons_append,List.append_assoc] using hh

theorem mixedEvenE (a q : Nat) (ss ts : List Seg) (U : List Bool) :
    ∃ n, 1≤n ∧ run0 table n
      (frontier (rep P a++inputs ss++rep Q (q+1)++[false]++twistInputs ts++E++U)) =
      some (frontier (rep P (a+1)++outputs ss++Z++rep Q (q+1)++oddOutputs ts++P++U)) := by
  let bs := List.replicate a .a++blocks ss++bridgeBlocks q++blocks ts
  let ps := List.replicate a .z1++pairs ss++(.o1::List.replicate (q+1) .o0)++oddPairs ts
  have hs : [true]++outs bs=fwords ps := by
    simp only [bs,ps,outsAppend,outsA,fwordsAppend,fwordsZ1,List.append_assoc]
    rw [←List.append_assoc [true],rotateP,List.append_assoc,←List.append_assoc [true],streamMany]
    simp only [List.append_assoc]
    rw [←List.append_assoc [true],evenBridgeStream,oddStreamMany]
  have hrev := congrArg List.reverse hs
  have hrev' : (outs bs).reverse++[true]=pairWords ps.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,fwordsReverse] using hrev
  have h : Turn.e.start++((outs bs).reverse++[true]) =
      Turn.e.pair++(pairWords ps.reverse++endStream false) := by
    rw [hrev']; simp [Turn.start,Turn.pair,endStream]
  have hi : ins bs=rep P a++inputs ss++rep Q (q+1)++[false]++twistInputs ts := by
    simp only [bs,insAppend,insA,inputMany ss,bridgeInput,twistInputMany ts,List.append_assoc]
  have ho : effect ps=rep P a++outputs ss++Z++rep Q (q+1)++oddOutputs ts := by
    simp [ps,effectAppend,effectO0,effectZ1,oddEffectMany,outputMany,effect,Pair.next,Z,List.append_assoc]
  have h1 := frontierReturn bs .e U ps.reverse false h
  rw [hi,accEffect,ho] at h1
  refine ⟨(rep P a++inputs ss++rep Q (q+1)++[false]++twistInputs ts).length+Turn.e.inp.length+2+pairCost ps.reverse+2,by omega,?_⟩
  simpa [Turn.inp,Turn.leftBit,E,P,rep,List.append_assoc] using h1

#print axioms mixedEvenE
end BB6Coverage.Agent41F421.Regular
