import F421CompressedTrace

namespace BB6Coverage.Agent41F421.Compressed
open Agent31Pump EpochWords
open Regular (fwords effect)

/-- Prepend a block to a packed boundary, without expanding its bit word. -/
def packOnto : List Piece → Packed → Packed
  | [],w => w
  | .bit b::ps,w => prependBit b (packOnto ps w)
  | .run p n::ps,w => prependRun p n (packOnto ps w)

theorem packOntoWord (xs : List Piece) (w : Packed) :
    (packOnto xs w).word=spell xs++w.word := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [packOnto,prependBitWord,prependRunWord,ih,spell,List.flatMap_cons,Piece.word,List.append_assoc] <;> rfl

theorem decodeAppend (xs ys : Runs) : decode (xs++ys)=decode xs++decode ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨p,n⟩; simp [decode,ih,List.append_assoc]

/-- The block checker retains only a small packed boundary. Its finalized
    output is an immutable run list; it is never re-evaluated by the next block. -/
theorem blockSound (xs : List Piece) (s t : Packed) (rs : Runs)
    (h : packOnto xs s=⟨t.lead,t.runs++rs⟩) :
    spell xs++s.word=t.word++decode rs := by
  rw [←packOntoWord,h]
  simp [Packed.word,decodeAppend,List.append_assoc]

theorem blockChain (xs ys : List Piece) (s t : Packed) (rs tail : Runs)
    (hx : spell xs++s.word=t.word++decode rs)
    (hy : spell ys=s.word++decode tail) :
    spell (xs++ys)=t.word++decode (rs++tail) := by
  rw [spellAppend,hy,←List.append_assoc,hx,decodeAppend,List.append_assoc]

/-- One proof object per block, concatenation only at the logical level. -/
structure PackedBlock where
  input : List Piece
  head : Packed
  rest : Runs

def packedEmpty : Packed := ⟨none,[]⟩

def BlockChain : List PackedBlock → Prop
  | [] => True
  | [c] => packOnto c.input packedEmpty=⟨c.head.lead,c.head.runs++c.rest⟩
  | c::d::cs => packOnto c.input d.head=⟨c.head.lead,c.head.runs++c.rest⟩ ∧ BlockChain (d::cs)

def chainHead : List PackedBlock → Packed
  | [] => packedEmpty
  | c::_ => c.head

def chainRuns (cs : List PackedBlock) : Runs := cs.flatMap PackedBlock.rest

def chainInput (cs : List PackedBlock) : List Piece := cs.flatMap PackedBlock.input

theorem chainSound (cs : List PackedBlock) (h : BlockChain cs) :
    spell (chainInput cs)=(chainHead cs).word++decode (chainRuns cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hs := blockSound c.input packedEmpty c.head c.rest h
      simpa [chainInput,chainHead,chainRuns,packedEmpty,Packed.word,decode] using hs
    | cons d ds =>
      have hx := blockSound c.input d.head c.head c.rest h.1
      have hy := ih h.2
      have hc := blockChain c.input (chainInput (d::ds)) d.head c.head c.rest (chainRuns (d::ds)) hx hy
      exact hc

/-- Concatenate block-normalized words even when their block partitions differ. -/
theorem chainEqual (xs ys : List PackedBlock) (hx : BlockChain xs) (hy : BlockChain ys)
    (he : chainHead xs=chainHead ys) (hr : chainRuns xs=chainRuns ys) :
    spell (chainInput xs)=spell (chainInput ys) := by
  rw [chainSound xs hx,chainSound ys hy,he,hr]

theorem Return.soundWord (w : Return) (hs : spell w.leftStream = spell w.rightStream) :
    run0 table w.cost (frontier (spell w.before)) = some (frontier (spell w.after)) := by
  change true :: spell (w.left.flatMap LeftChunk.output ++ w.turn.start.reverse.map .bit) = spell w.rightStream at hs
  simp only [Return.rightStream,spellAppend,spellBits,outputsWord,pairInputsWord] at hs
  change true :: (outs (brackets w.left) ++ w.turn.start.reverse) =
    endStream w.odd ++ fwords (pairing w.right) ++ w.turn.pair.reverse at hs
  have hc := congrArg List.reverse hs
  simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse,Regular.fwordsReverse] at hc
  have hturn : (endStream w.odd).reverse = endStream w.odd := by cases w.odd <;> rfl
  rw [hturn] at hc
  have hret := frontierReturn (brackets w.left) w.turn (spell w.suffix) (pairing w.right).reverse w.odd
    (by simpa only [List.append_assoc] using hc)
  rw [Regular.costReverse,leftLength,rightCost,Regular.accEffect] at hret
  simp only [Return.cost,Return.before,Return.after,spellAppend,inputsWord,spellBits,pairOutputsWord,List.append_assoc]
  have singleton (p : Bits) : spell [.run p 1] = p.word := rfl
  simpa only [List.append_assoc,singleton,Bits.word,List.cons_append,List.nil_append] using hret


#print axioms chainSound
#print axioms chainEqual
end BB6Coverage.Agent41F421.Compressed
