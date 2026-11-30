import BlockPair2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLBOneRAMacro1
open BB6BlockFAR2 BB6.Agent32BlockPair2
-- 1RB1RE1RC1RA0RD1LB1LB---1LE0LF0RB1LF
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
  | 5,false => some ⟨false,true,1⟩
  | 5,true => some ⟨true,false,5⟩
  | _,_ => none
def table : BB6Coverage.PartialMachine := partialTable M

def C : Cert := ⟨#[
  [(0,(Sym.ofCode 0))],
  [(0,(Sym.ofCode 3)),(1,(Sym.ofCode 3))],
  [(1,(Sym.ofCode 1))]
],#[
  [(0,(Sym.ofCode 0))],
  [(0,(Sym.ofCode 1))],
  [(1,(Sym.ofCode 1)),(2,(Sym.ofCode 1)),(12,(Sym.ofCode 1))],
  [(2,(Sym.ofCode 3)),(12,(Sym.ofCode 3))],
  [(3,(Sym.ofCode 3)),(4,(Sym.ofCode 3)),(6,(Sym.ofCode 3)),(9,(Sym.ofCode 3))],
  [(1,(Sym.ofCode 0)),(2,(Sym.ofCode 0)),(12,(Sym.ofCode 0))],
  [(5,(Sym.ofCode 3)),(0,(Sym.ofCode 3)),(13,(Sym.ofCode 3))],
  [(2,(Sym.ofCode 2)),(12,(Sym.ofCode 2))],
  [(3,(Sym.ofCode 2)),(4,(Sym.ofCode 2)),(6,(Sym.ofCode 2)),(9,(Sym.ofCode 2))],
  [(7,(Sym.ofCode 3)),(8,(Sym.ofCode 3)),(10,(Sym.ofCode 3)),(11,(Sym.ofCode 3))],
  [(5,(Sym.ofCode 2)),(0,(Sym.ofCode 2)),(13,(Sym.ofCode 2))],
  [(7,(Sym.ofCode 2)),(8,(Sym.ofCode 2)),(10,(Sym.ofCode 2)),(11,(Sym.ofCode 2))],
  [(3,(Sym.ofCode 1)),(4,(Sym.ofCode 1)),(6,(Sym.ofCode 1)),(9,(Sym.ofCode 1))],
  [(3,(Sym.ofCode 0)),(4,(Sym.ofCode 0)),(6,(Sym.ofCode 0)),(9,(Sym.ofCode 0))]
],#[
  [⟨⟨0,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),1⟩,2⟩,
    ⟨⟨5,false,(Sym.ofCode 0),2⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),2⟩,3⟩,
    ⟨⟨1,true,(Sym.ofCode 1),1⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 0),3⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),3⟩,4⟩,
    ⟨⟨1,true,(Sym.ofCode 3),2⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 0),4⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),4⟩,4⟩,
    ⟨⟨1,true,(Sym.ofCode 3),3⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),4⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 3),5⟩,6⟩,
    ⟨⟨5,false,(Sym.ofCode 0),6⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),6⟩,4⟩,
    ⟨⟨5,false,(Sym.ofCode 3),7⟩,9⟩,
    ⟨⟨5,false,(Sym.ofCode 3),8⟩,9⟩,
    ⟨⟨1,true,(Sym.ofCode 3),5⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),6⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 0),9⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),9⟩,4⟩,
    ⟨⟨1,false,(Sym.ofCode 3),1⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),7⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),8⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),9⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),2⟩,2⟩,
    ⟨⟨5,false,(Sym.ofCode 3),10⟩,9⟩,
    ⟨⟨1,true,(Sym.ofCode 1),2⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),10⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),3⟩,12⟩,
    ⟨⟨4,false,(Sym.ofCode 3),4⟩,12⟩,
    ⟨⟨5,false,(Sym.ofCode 3),11⟩,9⟩,
    ⟨⟨5,false,(Sym.ofCode 0),12⟩,0⟩,
    ⟨⟨5,false,(Sym.ofCode 3),12⟩,3⟩,
    ⟨⟨1,true,(Sym.ofCode 3),11⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),6⟩,12⟩,
    ⟨⟨1,true,(Sym.ofCode 3),0⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),3⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),4⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),12⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),6⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),9⟩,12⟩,
    ⟨⟨5,false,(Sym.ofCode 3),13⟩,6⟩,
    ⟨⟨1,true,(Sym.ofCode 1),9⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),13⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),12⟩,2⟩,
    ⟨⟨1,true,(Sym.ofCode 1),12⟩,1⟩],
  [⟨⟨2,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 0),0⟩,1⟩,
    ⟨⟨4,false,(Sym.ofCode 3),1⟩,2⟩,
    ⟨⟨5,false,(Sym.ofCode 3),2⟩,3⟩,
    ⟨⟨5,false,(Sym.ofCode 3),3⟩,4⟩,
    ⟨⟨1,true,(Sym.ofCode 1),0⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 3),4⟩,4⟩,
    ⟨⟨1,true,(Sym.ofCode 0),0⟩,2⟩,
    ⟨⟨4,true,(Sym.ofCode 1),1⟩,5⟩,
    ⟨⟨5,false,(Sym.ofCode 3),5⟩,6⟩,
    ⟨⟨4,true,(Sym.ofCode 3),2⟩,7⟩,
    ⟨⟨4,true,(Sym.ofCode 3),3⟩,8⟩,
    ⟨⟨4,true,(Sym.ofCode 3),4⟩,8⟩,
    ⟨⟨1,false,(Sym.ofCode 1),1⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 3),6⟩,4⟩,
    ⟨⟨5,false,(Sym.ofCode 3),7⟩,9⟩,
    ⟨⟨5,false,(Sym.ofCode 3),8⟩,9⟩,
    ⟨⟨2,true,(Sym.ofCode 1),0⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 3),6⟩,8⟩,
    ⟨⟨5,false,(Sym.ofCode 3),9⟩,4⟩,
    ⟨⟨1,false,(Sym.ofCode 3),1⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 0),1⟩,2⟩,
    ⟨⟨4,true,(Sym.ofCode 3),5⟩,10⟩,
    ⟨⟨4,true,(Sym.ofCode 3),9⟩,8⟩,
    ⟨⟨0,true,(Sym.ofCode 1),0⟩,10⟩,
    ⟨⟨4,false,(Sym.ofCode 3),2⟩,2⟩,
    ⟨⟨5,false,(Sym.ofCode 3),10⟩,9⟩,
    ⟨⟨4,true,(Sym.ofCode 2),2⟩,3⟩,
    ⟨⟨4,true,(Sym.ofCode 2),3⟩,4⟩,
    ⟨⟨4,true,(Sym.ofCode 2),4⟩,4⟩,
    ⟨⟨4,true,(Sym.ofCode 2),6⟩,4⟩,
    ⟨⟨4,true,(Sym.ofCode 3),7⟩,11⟩,
    ⟨⟨4,true,(Sym.ofCode 3),8⟩,11⟩,
    ⟨⟨4,true,(Sym.ofCode 2),9⟩,4⟩,
    ⟨⟨4,true,(Sym.ofCode 1),2⟩,5⟩,
    ⟨⟨4,true,(Sym.ofCode 3),10⟩,11⟩,
    ⟨⟨4,false,(Sym.ofCode 3),3⟩,12⟩,
    ⟨⟨4,false,(Sym.ofCode 3),4⟩,12⟩,
    ⟨⟨5,false,(Sym.ofCode 3),11⟩,9⟩,
    ⟨⟨1,true,(Sym.ofCode 1),1⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),2⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 0),2⟩,2⟩,
    ⟨⟨4,true,(Sym.ofCode 2),5⟩,6⟩,
    ⟨⟨4,true,(Sym.ofCode 2),0⟩,6⟩,
    ⟨⟨5,false,(Sym.ofCode 3),12⟩,3⟩,
    ⟨⟨4,true,(Sym.ofCode 3),11⟩,11⟩,
    ⟨⟨4,false,(Sym.ofCode 3),6⟩,12⟩,
    ⟨⟨4,true,(Sym.ofCode 3),0⟩,10⟩,
    ⟨⟨4,true,(Sym.ofCode 3),12⟩,7⟩,
    ⟨⟨4,true,(Sym.ofCode 2),7⟩,9⟩,
    ⟨⟨4,true,(Sym.ofCode 2),8⟩,9⟩,
    ⟨⟨4,true,(Sym.ofCode 2),10⟩,9⟩,
    ⟨⟨4,true,(Sym.ofCode 2),11⟩,9⟩,
    ⟨⟨1,true,(Sym.ofCode 3),2⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),12⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),3⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),4⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),6⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),9⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 1),3⟩,13⟩,
    ⟨⟨4,true,(Sym.ofCode 1),4⟩,13⟩,
    ⟨⟨4,true,(Sym.ofCode 1),6⟩,13⟩,
    ⟨⟨4,true,(Sym.ofCode 2),12⟩,3⟩,
    ⟨⟨4,false,(Sym.ofCode 3),9⟩,12⟩,
    ⟨⟨1,true,(Sym.ofCode 3),5⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),0⟩,1⟩,
    ⟨⟨5,false,(Sym.ofCode 3),13⟩,6⟩,
    ⟨⟨4,true,(Sym.ofCode 1),9⟩,13⟩,
    ⟨⟨4,true,(Sym.ofCode 3),13⟩,10⟩,
    ⟨⟨1,true,(Sym.ofCode 3),13⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),7⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),8⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),10⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 3),11⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 0),3⟩,12⟩,
    ⟨⟨4,true,(Sym.ofCode 0),4⟩,12⟩,
    ⟨⟨4,true,(Sym.ofCode 0),6⟩,12⟩,
    ⟨⟨4,true,(Sym.ofCode 0),9⟩,12⟩,
    ⟨⟨4,true,(Sym.ofCode 2),13⟩,6⟩,
    ⟨⟨4,false,(Sym.ofCode 3),12⟩,2⟩,
    ⟨⟨4,true,(Sym.ofCode 1),12⟩,5⟩,
    ⟨⟨1,true,(Sym.ofCode 1),12⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),3⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),4⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),6⟩,1⟩,
    ⟨⟨1,true,(Sym.ofCode 1),9⟩,1⟩,
    ⟨⟨4,true,(Sym.ofCode 0),12⟩,2⟩],
  [⟨⟨3,true,(Sym.ofCode 0),0⟩,1⟩]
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
end BB6.Agent32Raw30OneLBOneRAMacro1
