import F421Odd

namespace BB6Coverage.Agent41F421.Regular
open BB6Coverage Agent31Pump

/-- A bridge entered with the pending bit 1 emits Z,Q^h and removes
the pending bit. Entered without a pending bit it emits P^h and adds 1,
as in bridgeStream. Thus the bridge toggles the alignment. -/
theorem bridgeEvenStream (q : Nat) :
    [true]++outs (bridgeBlocks q)=fwords (.o1::List.replicate (q+1) .o0) := by
  rw [bridgeStream,fwordsZ1]
  change [true]++(rep P (q+1)++[true])=[true,true]++fwords (List.replicate (q+1) .o0)
  rw [fwordsO0]
  simp only [rep,P,List.cons_append,List.nil_append]
  congr 2
  change ([false]++rep P q)++[true]=rep Q (q+1)
  rw [rotateQ,List.append_assoc]
  change rep Q q++Q=rep Q (q+1)
  exact (rep_snoc Q q).symm

/-- Two bridges restore the even pairing alignment. The central regular
segments have odd output, and the final ones have even output. No size
bound on the three lists, or on the untouched suffix, is needed. -/
theorem doubleBridgeReturn (a q r : Nat) (ss ts us : List Seg) (U : List Bool) :
    run0 table (4*a+costs ss+8*(q+1)+oddCosts ts+4*(r+1)+costs us+10)
      (frontier (rep P a++inputs ss++rep Q (q+1)++[false]++
        inputs ts++rep Q (r+1)++[false]++inputs us++Z++U)) =
    some (frontier (rep P (a+1)++outputs ss++Z++rep Q (q+1)++
      oddOutputs ts++rep P (r+1)++outputs us++Q++U)) := by
  let bs0 := List.replicate a .a++blocks ss
  let ps0 := List.replicate a .z1++pairs ss
  let bs1 := bs0++bridgeBlocks q
  let ps1 := ps0++(.o1::List.replicate (q+1) .o0)
  let bs2 := bs1++blocks ts
  let ps2 := ps1++oddPairs ts
  let bs3 := bs2++bridgeBlocks r
  let ps3 := ps2++List.replicate (r+1) .z1
  let bs := bs3++blocks us
  let ps := ps3++pairs us
  have h0 : [true]++outs bs0=fwords ps0++[true] := streamAll a ss
  have h1 : [true]++outs bs1=fwords ps1 := by
    change [true]++outs (bs0++bridgeBlocks q)=fwords (ps0++(.o1::List.replicate (q+1) .o0))
    rw [outsAppend,←List.append_assoc,h0,List.append_assoc,bridgeEvenStream]
    simp only [ps0,fwordsAppend,List.append_assoc]
  have h2 : [true]++outs bs2=fwords ps2 := by
    change [true]++outs (bs1++blocks ts)=fwords (ps1++oddPairs ts)
    rw [outsAppend,←List.append_assoc,h1,oddStreamMany]
    simp only [ps1,fwordsAppend,List.append_assoc]
  have h3 : [true]++outs bs3=fwords ps3++[true] := by
    change [true]++outs (bs2++bridgeBlocks r)=fwords (ps2++List.replicate (r+1) .z1)++[true]
    rw [outsAppend,←List.append_assoc,h2,bridgeStream]
    simp only [ps2,fwordsAppend,List.append_assoc]
  have hs : [true]++outs bs=fwords ps++[true] := by
    change [true]++outs (bs3++blocks us)=fwords (ps3++pairs us)++[true]
    rw [outsAppend,←List.append_assoc,h3,List.append_assoc,streamMany]
    simp only [ps3,fwordsAppend,List.append_assoc]
  have hstream := congrArg List.reverse hs
  have hs' : (outs bs).reverse++[true]=[true]++pairWords ps.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,fwordsReverse] using hstream
  have h : Turn.d.start++((outs bs).reverse++[true]) =
      Turn.d.pair++(pairWords ps.reverse++endStream false) := by
    rw [hs']
    simp [Turn.start,Turn.pair,endStream]
  have hi : ins bs=rep P a++inputs ss++rep Q (q+1)++[false]++
      inputs ts++rep Q (r+1)++[false]++inputs us := by
    simp [bs,bs3,bs2,bs1,bs0,insAppend,insA,inputMany,bridgeInput,List.append_assoc]
  have ho : effect ps=rep P a++outputs ss++Z++rep Q (q+1)++
      oddOutputs ts++rep P (r+1)++outputs us := by
    simp [ps,ps3,ps2,ps1,ps0,effectAppend,effectZ1,effectO0,outputMany,
      oddEffectMany,effect,Pair.next,Z,List.append_assoc]
  have hc : (ins bs).length+Turn.d.inp.length+2+pairCost ps.reverse+2=
      4*a+costs ss+8*(q+1)+oddCosts ts+4*(r+1)+costs us+10 := by
    rw [hi,costReverse]
    simp only [ps,ps3,ps2,ps1,ps0,List.length_append,repLength,P,Q,List.length_cons,
      List.length_nil,costAppend,costRep,pairCost,Pair.cost,Turn.inp]
    have hss := costMany ss
    have hts := oddCostMany ts
    have hus := costMany us
    omega
  have H := frontierReturn bs .d U ps.reverse false h
  rw [hc,hi,accEffect,ho] at H
  simpa only [Turn.inp,Turn.leftBit,Bool.not_false,Bool.not_true,P,Q,Z,rep,
    List.cons_append,List.nil_append,List.append_assoc] using H

#print axioms doubleBridgeReturn
end BB6Coverage.Agent41F421.Regular
