import BlockPair2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLBOneRAMacro0
open BB6BlockFAR2 BB6.Agent32BlockPair2
-- 1RB1RE1RC1RA0RD1LB1LB---1LE0LF0RA1LF
def M : Table := fun q b => match q.val,b with
  | 0,false => some ⟨true,true,1⟩
  | 0,true => some ⟨true,true,4⟩
  | 1,false => some ⟨true,true,2⟩
  | 1,true => some ⟨true,true,0⟩
  | 2,false => some ⟨false,true,3⟩
  | 2,true => some ⟨true,false,1⟩
  | 3,false => some ⟨true,false,1⟩
  | 4,false => some ⟨true,false,4⟩
  | 4,true => some ⟨false,false,5⟩
  | 5,false => some ⟨false,true,0⟩
  | 5,true => some ⟨true,false,5⟩
  | _,_ => none
def table : BB6Coverage.PartialMachine := partialTable M

def C : Cert := ⟨#[
  [(0,(Sym.ofCode 0))],
  [(0,(Sym.ofCode 3)),(1,(Sym.ofCode 3))]
],#[
  [(0,(Sym.ofCode 0))],
  [(0,(Sym.ofCode 1)),(1,(Sym.ofCode 1)),(2,(Sym.ofCode 1)),(3,(Sym.ofCode 1))],
  [(1,(Sym.ofCode 3)),(2,(Sym.ofCode 3)),(3,(Sym.ofCode 3))],
  [(0,(Sym.ofCode 2)),(1,(Sym.ofCode 2)),(2,(Sym.ofCode 2)),(3,(Sym.ofCode 2))]
],#[
  [⟨⟨0,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),1⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 0),1⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),1⟩,2⟩,
    ⟨⟨0,true,(Sym.ofCode 1),0⟩,3⟩,
    ⟨⟨0,true,(Sym.ofCode 1),1⟩,3⟩,
    ⟨⟨5,false,(Sym.ofCode 0),2⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),2⟩,2⟩,
    ⟨⟨5,false,(Sym.ofCode 0),3⟩,0⟩,
    ⟨⟨0,true,(Sym.ofCode 3),1⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 3),2⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 2),0⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 2),1⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 1),2⟩,3⟩,
    ⟨⟨0,true,(Sym.ofCode 2),2⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 3),3⟩,2⟩,
    ⟨⟨0,true,(Sym.ofCode 3),3⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 1),3⟩,3⟩,
    ⟨⟨0,true,(Sym.ofCode 2),3⟩,1⟩],
  [⟨⟨2,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),1⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 3),1⟩,2⟩,
    ⟨⟨5,false,(Sym.ofCode 3),2⟩,2⟩,
    ⟨⟨0,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 1),0⟩,3⟩,
    ⟨⟨0,true,(Sym.ofCode 1),1⟩,3⟩,
    ⟨⟨0,true,(Sym.ofCode 1),2⟩,3⟩,
    ⟨⟨5,false,(Sym.ofCode 3),3⟩,2⟩,
    ⟨⟨0,true,(Sym.ofCode 3),1⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 3),2⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 3),3⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 1),3⟩,3⟩,
    ⟨⟨0,true,(Sym.ofCode 2),0⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 2),1⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 2),2⟩,1⟩,
    ⟨⟨0,true,(Sym.ofCode 2),3⟩,1⟩]
]⟩

theorem zeroL : (0,Sym.zero) ∈ atEdge C.left 0 := by decide
theorem zeroR : (0,Sym.zero) ∈ atEdge C.right 0 := by decide
theorem rows_ok : C.rowsCheck M = true := by decide

def entryConfig : BlockConfig := ⟨0,true,[],[]⟩

theorem entry : run M 0 primBlank = some entryConfig.render := by
  simp [entryConfig,BlockConfig.render,render,Sym.zero,leftRay,rightRay,blank_cons,primBlank,run,EntryPos]

theorem entry_ok : C.Invariant entryConfig := by
  exact ⟨0,0,rfl,rfl,by decide⟩

theorem never (m : BB6Coverage.Machine) (hm : BB6Coverage.compatible table m) :
    BB6Coverage.NeverHalts m :=
  transfer_never M m hm (C.forever_from_entry M zeroL zeroR rows_ok entryConfig entry_ok 0 entry)

#print axioms never
end BB6.Agent32Raw30OneLBOneRAMacro0
