import Raw44Cross76Table
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent35.CrossingLeaf76
open BB6Coverage Agent35.CrossingHistory Agent35.CrossingRegular Agent35.ScanInvariant Agent35.CrossingPackedFrontier

namespace Phase1
def lang : DFA := ⟨#[(0,0),(2,0),(3,0),(4,0),(0,5),(0,6),(0,7),(8,9),(10,0),(0,11),(0,12),(0,13),(0,14),(13,0),(0,15),(16,0),(17,18),(0,19),(0,20),(0,21),(0,22),(0,23),(24,0),(0,25),(26,0),(0,27),(28,0),(0,29),(30,0),(31,32),(0,33),(34,0),(0,28),(0,35),(0,36),(0,37),(0,38),(0,9),(0,39),(40,41),(42,43),(0,44),(45,46),(0,47),(0,48),(49,0),(0,50),(0,51),(52,53),(0,54),(0,55),(56,57),(13,58),(0,59),(0,60),(61,62),(63,0),(0,32),(0,64),(13,11),(0,65),(66,67),(0,68),(0,69),(0,70),(71,0),(28,72),(0,73),(74,75),(0,76),(77,9),(78,0),(0,79),(0,80),(81,0),(82,83),(0,84),(85,0),(0,57),(0,86),(87,0),(0,88),(89,90),(0,91),(92,0),(0,93),(94,95),(96,0),(0,97),(28,98),(0,99),(0,100),(101,0),(0,102),(103,104),(0,105),(0,106),(0,107),(0,108),(0,109),(110,0),(0,18),(0,78),(0,111),(0,112),(0,113),(0,114),(77,35),(0,115),(116,0),(0,117),(0,118),(0,119),(120,11),(0,26),(40,121),(122,0),(0,123),(0,124),(125,0),(13,33),(0,126),(0,127),(0,128),(129,0),(130,0),(77,48),(0,131),(71,57),(132,93),(0,133),(0,134),(28,33),(0,30),(77,0)],#[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def hist : Nat → History
  | 0 => []
  | 1 => [(1,1)]
  | 2 => [(2,3)]
  | 3 => [(3,3)]
  | _ => []
def es : List Edge := [⟨0,false,false,0⟩,⟨0,true,true,0⟩,⟨1,false,true,2⟩,⟨2,false,true,3⟩,⟨3,false,true,0⟩]
theorem cell0 : Cell table (hist 0) false (hist 0) false :=
  (Cell.idle false)
theorem cell1 : Cell table (hist 0) true (hist 0) true :=
  (Cell.idle true)
theorem cell2 : Cell table (hist 1) false (hist 2) true :=
  (@Cell.more table 1 1 [] false true true [(2,3)] [] (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel))) (Cell.idle true))
theorem cell3 : Cell table (hist 2) false (hist 3) true :=
  (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true))
theorem cell4 : Cell table (hist 3) false (hist 0) true :=
  (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true))
theorem localValid : ∀ e ∈ es, Cell table (hist e.src) e.x (hist e.dst) e.y := by
  intro e he
  simp only [es,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
def finals : List Nat := [0,3,2,1]
theorem zeroFinal : ∀ s ∈ finals, ∃ n out, Path es s (List.replicate n false) out 0 := by
  intro s hs
  simp only [finals,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨0,[],(Path.nil 0)⟩
  · exact ⟨1,[true],(Path.cons (⟨3,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0))⟩
  · exact ⟨2,[true,true],(Path.cons (⟨2,false,true,3⟩ : Edge) (by decide +kernel) (Path.cons (⟨3,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0)))⟩
  · exact ⟨3,[true,true,true],(Path.cons (⟨1,false,true,2⟩ : Edge) (by decide +kernel) (Path.cons (⟨2,false,true,3⟩ : Edge) (by decide +kernel) (Path.cons (⟨3,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0))))⟩
def domains : List DomainRow := [⟨1,[1]⟩,⟨2,[2]⟩,⟨3,[3]⟩,⟨4,[0]⟩,⟨5,[0]⟩,⟨6,[0]⟩,⟨7,[0]⟩,⟨8,[0]⟩,⟨9,[0]⟩,⟨10,[0]⟩,⟨11,[0]⟩,⟨12,[0]⟩,⟨13,[0]⟩,⟨14,[0]⟩,⟨15,[0]⟩,⟨16,[0]⟩,⟨17,[0]⟩,⟨18,[0]⟩,⟨19,[0]⟩,⟨20,[0]⟩,⟨21,[0]⟩,⟨22,[0]⟩,⟨23,[0]⟩,⟨24,[0]⟩,⟨25,[0]⟩,⟨26,[0]⟩,⟨27,[0]⟩,⟨28,[0]⟩,⟨29,[0]⟩,⟨30,[0]⟩,⟨31,[0]⟩,⟨32,[0]⟩,⟨33,[0]⟩,⟨34,[0]⟩,⟨35,[0]⟩,⟨36,[0]⟩,⟨37,[0]⟩,⟨38,[0]⟩,⟨39,[0]⟩,⟨40,[0]⟩,⟨41,[0]⟩,⟨42,[0]⟩,⟨43,[0]⟩,⟨44,[0]⟩,⟨45,[0]⟩,⟨46,[0]⟩,⟨47,[0]⟩,⟨48,[0]⟩,⟨49,[0]⟩,⟨50,[0]⟩,⟨51,[0]⟩,⟨52,[0]⟩,⟨53,[0]⟩,⟨54,[0]⟩,⟨55,[0]⟩,⟨56,[0]⟩,⟨57,[0]⟩,⟨58,[0]⟩,⟨59,[0]⟩,⟨60,[0]⟩,⟨61,[0]⟩,⟨62,[0]⟩,⟨63,[0]⟩,⟨64,[0]⟩,⟨65,[0]⟩,⟨66,[0]⟩,⟨67,[0]⟩,⟨68,[0]⟩,⟨69,[0]⟩,⟨70,[0]⟩,⟨71,[0]⟩,⟨72,[0]⟩,⟨73,[0]⟩,⟨74,[0]⟩,⟨75,[0]⟩,⟨76,[0]⟩,⟨77,[0]⟩,⟨78,[0]⟩,⟨79,[0]⟩,⟨80,[0]⟩,⟨81,[0]⟩,⟨82,[0]⟩,⟨83,[0]⟩,⟨84,[0]⟩,⟨85,[0]⟩,⟨86,[0]⟩,⟨87,[0]⟩,⟨88,[0]⟩,⟨89,[0]⟩,⟨90,[0]⟩,⟨91,[0]⟩,⟨92,[0]⟩,⟨93,[0]⟩,⟨94,[0]⟩,⟨95,[0]⟩,⟨96,[0]⟩,⟨97,[0]⟩,⟨98,[0]⟩,⟨99,[0]⟩,⟨100,[0]⟩,⟨101,[0]⟩,⟨102,[0]⟩,⟨103,[0]⟩,⟨104,[0]⟩,⟨105,[0]⟩,⟨106,[0]⟩,⟨107,[0]⟩,⟨108,[0]⟩,⟨109,[0]⟩,⟨110,[0]⟩,⟨111,[0]⟩,⟨112,[0]⟩,⟨113,[0]⟩,⟨114,[0]⟩,⟨115,[0]⟩,⟨116,[0]⟩,⟨117,[0]⟩,⟨118,[0]⟩,⟨119,[0]⟩,⟨120,[0]⟩,⟨121,[0]⟩,⟨122,[0]⟩,⟨123,[0]⟩,⟨124,[0]⟩,⟨125,[0]⟩,⟨126,[0]⟩,⟨127,[0]⟩,⟨128,[0]⟩,⟨129,[0]⟩,⟨130,[0]⟩,⟨131,[0]⟩,⟨132,[0]⟩,⟨133,[0]⟩,⟨134,[0]⟩]
def images : List ImageRow := [⟨1,2,1⟩,⟨2,3,2⟩,⟨3,4,3⟩,⟨4,5,0⟩,⟨5,6,0⟩,⟨6,7,0⟩,⟨7,8,0⟩,⟨8,9,0⟩,⟨9,10,0⟩,⟨10,11,0⟩,⟨11,12,0⟩,⟨12,13,0⟩,⟨13,14,0⟩,⟨14,15,0⟩,⟨15,16,0⟩,⟨16,17,0⟩,⟨17,18,0⟩,⟨18,19,0⟩,⟨19,20,0⟩,⟨20,21,0⟩,⟨21,22,0⟩,⟨22,23,0⟩,⟨23,24,0⟩,⟨24,25,0⟩,⟨25,26,0⟩,⟨26,27,0⟩,⟨27,28,0⟩,⟨28,29,0⟩,⟨29,30,0⟩,⟨30,31,0⟩,⟨31,32,0⟩,⟨32,33,0⟩,⟨33,34,0⟩,⟨34,35,0⟩,⟨35,36,0⟩,⟨36,37,0⟩,⟨37,38,0⟩,⟨38,39,0⟩,⟨39,40,0⟩,⟨40,41,0⟩,⟨41,42,0⟩,⟨42,43,0⟩,⟨43,44,0⟩,⟨44,45,0⟩,⟨45,46,0⟩,⟨46,47,0⟩,⟨47,48,0⟩,⟨48,50,0⟩,⟨49,51,0⟩,⟨50,52,0⟩,⟨51,53,0⟩,⟨52,55,0⟩,⟨53,56,0⟩,⟨54,57,0⟩,⟨55,58,0⟩,⟨56,59,0⟩,⟨57,60,0⟩,⟨58,62,0⟩,⟨59,63,0⟩,⟨60,64,0⟩,⟨61,65,0⟩,⟨62,66,0⟩,⟨63,67,0⟩,⟨64,69,0⟩,⟨65,70,0⟩,⟨66,71,0⟩,⟨67,72,0⟩,⟨68,73,0⟩,⟨69,74,0⟩,⟨70,76,0⟩,⟨71,77,0⟩,⟨72,78,0⟩,⟨73,79,0⟩,⟨74,80,0⟩,⟨75,81,0⟩,⟨76,82,0⟩,⟨77,49,0⟩,⟨78,75,0⟩,⟨79,83,0⟩,⟨80,84,0⟩,⟨81,85,0⟩,⟨82,86,0⟩,⟨83,87,0⟩,⟨84,88,0⟩,⟨85,54,0⟩,⟨86,89,0⟩,⟨87,90,0⟩,⟨88,91,0⟩,⟨89,92,0⟩,⟨90,93,0⟩,⟨91,94,0⟩,⟨92,95,0⟩,⟨93,61,0⟩,⟨94,96,0⟩,⟨95,97,0⟩,⟨96,98,0⟩,⟨97,99,0⟩,⟨98,37,0⟩,⟨99,100,0⟩,⟨100,101,0⟩,⟨101,102,0⟩,⟨102,68,0⟩,⟨103,103,0⟩,⟨104,104,0⟩,⟨105,105,0⟩,⟨106,106,0⟩,⟨107,107,0⟩,⟨108,39,0⟩,⟨109,108,0⟩,⟨110,109,0⟩,⟨111,110,0⟩,⟨112,111,0⟩,⟨113,112,0⟩,⟨114,113,0⟩,⟨115,40,0⟩,⟨116,114,0⟩,⟨117,115,0⟩,⟨118,116,0⟩,⟨119,117,0⟩,⟨120,118,0⟩,⟨121,42,0⟩,⟨122,119,0⟩,⟨123,120,0⟩,⟨124,121,0⟩,⟨125,122,0⟩,⟨126,45,0⟩,⟨127,123,0⟩,⟨128,124,0⟩,⟨129,125,0⟩,⟨130,126,0⟩,⟨131,127,0⟩,⟨132,128,0⟩,⟨133,129,0⟩,⟨134,130,0⟩]
theorem domainChecked : domains.all (domainOK lang es finals domains) = true := by decide +kernel
theorem padChecked : ∀ s, lang.ok s = true → lang.ok (lang.step s false) = true :=
  pad_of_finite lang (by decide +kernel)
end Phase1

end BB6Coverage.Agent35.CrossingLeaf76
