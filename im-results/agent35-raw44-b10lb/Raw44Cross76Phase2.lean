import Raw44Cross76Table
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent35.CrossingLeaf76
open BB6Coverage Agent35.CrossingHistory Agent35.CrossingRegular Agent35.ScanInvariant Agent35.CrossingPackedFrontier

namespace Phase2
def lang : DFA := ⟨#[(0,0),(2,0),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(9,10),(11,0),(0,12),(0,13),(0,14),(0,15),(14,0),(0,16),(17,0),(18,19),(0,20),(0,21),(0,22),(0,23),(0,24),(25,0),(0,26),(27,0),(0,28),(29,0),(0,30),(31,0),(32,33),(0,34),(35,0),(0,29),(0,36),(0,37),(0,38),(0,39),(0,10),(0,40),(41,42),(43,44),(0,45),(46,47),(0,48),(49,50),(51,0),(0,52),(0,53),(54,0),(55,56),(0,57),(0,58),(59,60),(0,61),(14,62),(0,63),(0,64),(65,66),(67,0),(0,33),(0,68),(0,69),(14,12),(0,70),(71,72),(0,73),(0,74),(0,75),(0,76),(77,0),(29,78),(0,79),(80,81),(0,82),(0,60),(49,10),(75,0),(0,83),(0,84),(85,0),(86,87),(0,88),(0,89),(90,0),(0,91),(92,93),(0,94),(95,0),(96,97),(98,0),(0,99),(29,37),(0,100),(0,101),(102,0),(103,104),(0,105),(0,106),(0,107),(0,108),(109,0),(0,19),(0,110),(0,111),(0,112),(0,113),(49,36),(114,0),(0,115),(0,116),(0,117),(118,12),(0,27),(119,0),(0,120),(0,121),(122,0),(14,34),(0,123),(0,124),(125,0),(126,0),(0,127),(77,60),(128,61),(0,129),(0,130),(29,34),(0,31),(49,0)],#[false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def hist : Nat → History
  | 0 => []
  | 1 => [(1,1)]
  | 2 => [(0,1),(2,1)]
  | 3 => [(1,1),(3,1),(2,1)]
  | 4 => [(0,1),(2,3)]
  | 5 => [(1,1),(3,3)]
  | 6 => [(4,1),(3,3)]
  | 7 => [(0,1),(2,3),(0,1),(2,3)]
  | 8 => [(1,1),(3,3),(4,1),(3,3)]
  | 9 => [(4,1),(3,3),(4,1),(3,3)]
  | 10 => [(2,1)]
  | 11 => [(1,1),(2,1)]
  | 12 => [(2,1),(3,1),(2,1)]
  | 13 => [(2,3),(0,1),(2,3)]
  | 14 => [(3,1),(2,1)]
  | 15 => [(1,1),(2,1),(2,1)]
  | 16 => [(3,1),(2,1),(3,1),(2,1)]
  | 17 => [(1,1),(2,1),(2,3)]
  | 18 => [(3,1),(2,1),(3,3)]
  | 19 => [(1,1),(2,3)]
  | 20 => [(3,3)]
  | 21 => [(5,1)]
  | 22 => [(2,1),(2,1)]
  | 23 => [(2,3)]
  | 24 => [(3,3),(4,1),(3,3)]
  | 25 => [(5,1),(5,1)]
  | _ => []
def es : List Edge := [⟨0,false,false,0⟩,⟨0,true,true,0⟩,⟨2,false,false,3⟩,⟨4,false,true,5⟩,⟨4,true,true,6⟩,⟨7,false,true,8⟩,⟨7,true,true,9⟩,⟨1,false,false,10⟩,⟨11,false,false,12⟩,⟨11,false,true,13⟩,⟨11,true,false,14⟩,⟨15,true,false,16⟩,⟨17,true,true,18⟩,⟨19,true,true,20⟩,⟨3,false,true,13⟩,⟨5,false,true,10⟩,⟨5,true,true,0⟩,⟨8,true,true,21⟩,⟨10,false,false,14⟩,⟨10,true,true,4⟩,⟨22,false,false,16⟩,⟨22,true,true,7⟩,⟨12,true,true,7⟩,⟨23,false,true,20⟩,⟨13,false,true,24⟩,⟨14,true,false,2⟩,⟨14,true,true,4⟩,⟨16,true,true,7⟩,⟨18,true,true,2⟩,⟨20,false,true,0⟩,⟨24,false,true,21⟩,⟨6,true,true,21⟩,⟨9,true,true,25⟩,⟨21,false,false,10⟩,⟨21,false,true,23⟩,⟨21,true,false,11⟩,⟨21,true,true,19⟩,⟨25,false,false,22⟩,⟨25,true,false,15⟩,⟨25,true,true,17⟩]
theorem cell0 : Cell table (hist 0) false (hist 0) false :=
  (Cell.idle false)
theorem cell1 : Cell table (hist 0) true (hist 0) true :=
  (Cell.idle true)
theorem cell2 : Cell table (hist 2) false (hist 3) false :=
  (@Cell.more table 0 1 [(2,1)] false false false [(1,1)] [(3,1),(2,1)] (@Visit.call table 0 false 1 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 1 [] false false false [(3,1),(2,1)] [] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false)))
theorem cell3 : Cell table (hist 4) false (hist 5) true :=
  (@Cell.more table 0 1 [(2,3)] false false true [(1,1)] [(3,3)] (@Visit.call table 0 false 1 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true)))
theorem cell4 : Cell table (hist 4) true (hist 6) true :=
  (@Cell.more table 0 1 [(2,3)] true false true [(4,1)] [(3,3)] (@Visit.call table 0 true 4 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true)))
theorem cell5 : Cell table (hist 7) false (hist 8) true :=
  (@Cell.more table 0 1 [(2,3),(0,1),(2,3)] false false true [(1,1)] [(3,3),(4,1),(3,3)] (@Visit.call table 0 false 1 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [(0,1),(2,3)] false true true [(3,3)] [(4,1),(3,3)] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (@Cell.more table 0 1 [(2,3)] true false true [(4,1)] [(3,3)] (@Visit.call table 0 true 4 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true)))))
theorem cell6 : Cell table (hist 7) true (hist 9) true :=
  (@Cell.more table 0 1 [(2,3),(0,1),(2,3)] true false true [(4,1)] [(3,3),(4,1),(3,3)] (@Visit.call table 0 true 4 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [(0,1),(2,3)] false true true [(3,3)] [(4,1),(3,3)] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (@Cell.more table 0 1 [(2,3)] true false true [(4,1)] [(3,3)] (@Visit.call table 0 true 4 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true)))))
theorem cell7 : Cell table (hist 1) false (hist 10) false :=
  (@Cell.more table 1 1 [] false false false [(2,1)] [] (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (Cell.idle false))
theorem cell8 : Cell table (hist 11) false (hist 12) false :=
  (@Cell.more table 1 1 [(2,1)] false false false [(2,1)] [(3,1),(2,1)] (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 1 [] false false false [(3,1),(2,1)] [] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false)))
theorem cell9 : Cell table (hist 11) false (hist 13) true :=
  (@Cell.more table 1 1 [(2,1)] false true true [(2,3)] [(0,1),(2,3)] (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel))) (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true)))
theorem cell10 : Cell table (hist 11) true (hist 14) false :=
  (@Cell.more table 1 1 [(2,1)] true false false [] [(3,1),(2,1)] (@Visit.leave table 1 1 true false (by decide +kernel)) (@Cell.more table 2 1 [] false false false [(3,1),(2,1)] [] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false)))
theorem cell11 : Cell table (hist 15) true (hist 16) false :=
  (@Cell.more table 1 1 [(2,1),(2,1)] true false false [] [(3,1),(2,1),(3,1),(2,1)] (@Visit.leave table 1 1 true false (by decide +kernel)) (@Cell.more table 2 1 [(2,1)] false false false [(3,1),(2,1)] [(3,1),(2,1)] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (@Cell.more table 2 1 [] false false false [(3,1),(2,1)] [] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false))))
theorem cell12 : Cell table (hist 17) true (hist 18) true :=
  (@Cell.more table 1 1 [(2,1),(2,3)] true false true [] [(3,1),(2,1),(3,3)] (@Visit.leave table 1 1 true false (by decide +kernel)) (@Cell.more table 2 1 [(2,3)] false false true [(3,1),(2,1)] [(3,3)] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true))))
theorem cell13 : Cell table (hist 19) true (hist 20) true :=
  (@Cell.more table 1 1 [(2,3)] true false true [] [(3,3)] (@Visit.leave table 1 1 true false (by decide +kernel)) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true)))
theorem cell14 : Cell table (hist 3) false (hist 13) true :=
  (@Cell.more table 1 1 [(3,1),(2,1)] false true true [(2,3)] [(0,1),(2,3)] (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel))) (@Cell.more table 3 1 [(2,1)] true true true [] [(0,1),(2,3)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true))))
theorem cell15 : Cell table (hist 5) false (hist 10) true :=
  (@Cell.more table 1 1 [(3,3)] false false true [(2,1)] [] (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true)))
theorem cell16 : Cell table (hist 5) true (hist 0) true :=
  (@Cell.more table 1 1 [(3,3)] true false true [] [] (@Visit.leave table 1 1 true false (by decide +kernel)) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true)))
theorem cell17 : Cell table (hist 8) true (hist 21) true :=
  (@Cell.more table 1 1 [(3,3),(4,1),(3,3)] true false true [] [(5,1)] (@Visit.leave table 1 1 true false (by decide +kernel)) (@Cell.more table 3 3 [(4,1),(3,3)] false true true [] [(5,1)] (@Visit.leave table 3 3 false true (by decide +kernel)) (@Cell.more table 4 1 [(3,3)] true false true [(5,1)] [] (@Visit.call table 4 true 5 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true)))))
theorem cell18 : Cell table (hist 10) false (hist 14) false :=
  (@Cell.more table 2 1 [] false false false [(3,1),(2,1)] [] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false))
theorem cell19 : Cell table (hist 10) true (hist 4) true :=
  (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true))
theorem cell20 : Cell table (hist 22) false (hist 16) false :=
  (@Cell.more table 2 1 [(2,1)] false false false [(3,1),(2,1)] [(3,1),(2,1)] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (@Cell.more table 2 1 [] false false false [(3,1),(2,1)] [] (@Visit.call table 2 false 3 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false)))
theorem cell21 : Cell table (hist 22) true (hist 7) true :=
  (@Cell.more table 2 1 [(2,1)] true true true [(0,1),(2,3)] [(0,1),(2,3)] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true)))
theorem cell22 : Cell table (hist 12) true (hist 7) true :=
  (@Cell.more table 2 1 [(3,1),(2,1)] true true true [(0,1),(2,3)] [(0,1),(2,3)] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (@Cell.more table 3 1 [(2,1)] true true true [] [(0,1),(2,3)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true))))
theorem cell23 : Cell table (hist 23) false (hist 20) true :=
  (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true))
theorem cell24 : Cell table (hist 13) false (hist 24) true :=
  (@Cell.more table 2 3 [(0,1),(2,3)] false true true [(3,3)] [(4,1),(3,3)] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (@Cell.more table 0 1 [(2,3)] true false true [(4,1)] [(3,3)] (@Visit.call table 0 true 4 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 2 3 [] false true true [(3,3)] [] (@Visit.call table 2 false 3 3 false [] 3 true (by decide +kernel) (@Visit.leave table 3 3 false true (by decide +kernel))) (Cell.idle true))))
theorem cell25 : Cell table (hist 14) true (hist 2) false :=
  (@Cell.more table 3 1 [(2,1)] true true false [] [(0,1),(2,1)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [] true false false [(0,1),(2,1)] [] (@Visit.call table 2 true 0 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false)))
theorem cell26 : Cell table (hist 14) true (hist 4) true :=
  (@Cell.more table 3 1 [(2,1)] true true true [] [(0,1),(2,3)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true)))
theorem cell27 : Cell table (hist 16) true (hist 7) true :=
  (@Cell.more table 3 1 [(2,1),(3,1),(2,1)] true true true [] [(0,1),(2,3),(0,1),(2,3)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [(3,1),(2,1)] true true true [(0,1),(2,3)] [(0,1),(2,3)] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (@Cell.more table 3 1 [(2,1)] true true true [] [(0,1),(2,3)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [] true true true [(0,1),(2,3)] [] (@Visit.call table 2 true 0 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true)))))
theorem cell28 : Cell table (hist 18) true (hist 2) true :=
  (@Cell.more table 3 1 [(2,1),(3,3)] true true true [] [(0,1),(2,1)] (@Visit.leave table 3 1 true true (by decide +kernel)) (@Cell.more table 2 1 [(3,3)] true false true [(0,1),(2,1)] [] (@Visit.call table 2 true 0 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true))))
theorem cell29 : Cell table (hist 20) false (hist 0) true :=
  (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true))
theorem cell30 : Cell table (hist 24) false (hist 21) true :=
  (@Cell.more table 3 3 [(4,1),(3,3)] false true true [] [(5,1)] (@Visit.leave table 3 3 false true (by decide +kernel)) (@Cell.more table 4 1 [(3,3)] true false true [(5,1)] [] (@Visit.call table 4 true 5 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true))))
theorem cell31 : Cell table (hist 6) true (hist 21) true :=
  (@Cell.more table 4 1 [(3,3)] true false true [(5,1)] [] (@Visit.call table 4 true 5 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true)))
theorem cell32 : Cell table (hist 9) true (hist 25) true :=
  (@Cell.more table 4 1 [(3,3),(4,1),(3,3)] true false true [(5,1)] [(5,1)] (@Visit.call table 4 true 5 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 3 3 [(4,1),(3,3)] false true true [] [(5,1)] (@Visit.leave table 3 3 false true (by decide +kernel)) (@Cell.more table 4 1 [(3,3)] true false true [(5,1)] [] (@Visit.call table 4 true 5 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 3 3 [] false true true [] [] (@Visit.leave table 3 3 false true (by decide +kernel)) (Cell.idle true)))))
theorem cell33 : Cell table (hist 21) false (hist 10) false :=
  (@Cell.more table 5 1 [] false false false [(2,1)] [] (@Visit.call table 5 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (Cell.idle false))
theorem cell34 : Cell table (hist 21) false (hist 23) true :=
  (@Cell.more table 5 1 [] false true true [(2,3)] [] (@Visit.call table 5 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel))) (Cell.idle true))
theorem cell35 : Cell table (hist 21) true (hist 11) false :=
  (@Cell.more table 5 1 [] true false false [(1,1),(2,1)] [] (@Visit.call table 5 true 1 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (Cell.idle false))
theorem cell36 : Cell table (hist 21) true (hist 19) true :=
  (@Cell.more table 5 1 [] true true true [(1,1),(2,3)] [] (@Visit.call table 5 true 1 1 false [(2,3)] 1 true (by decide +kernel) (@Visit.call table 1 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel)))) (Cell.idle true))
theorem cell37 : Cell table (hist 25) false (hist 22) false :=
  (@Cell.more table 5 1 [(5,1)] false false false [(2,1)] [(2,1)] (@Visit.call table 5 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (@Cell.more table 5 1 [] false false false [(2,1)] [] (@Visit.call table 5 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (Cell.idle false)))
theorem cell38 : Cell table (hist 25) true (hist 15) false :=
  (@Cell.more table 5 1 [(5,1)] true false false [(1,1),(2,1)] [(2,1)] (@Visit.call table 5 true 1 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (@Cell.more table 5 1 [] false false false [(2,1)] [] (@Visit.call table 5 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel))) (Cell.idle false)))
theorem cell39 : Cell table (hist 25) true (hist 17) true :=
  (@Cell.more table 5 1 [(5,1)] true false true [(1,1),(2,1)] [(2,3)] (@Visit.call table 5 true 1 1 false [(2,1)] 1 false (by decide +kernel) (@Visit.call table 1 false 2 1 true [] 1 false (by decide +kernel) (@Visit.leave table 1 1 true false (by decide +kernel)))) (@Cell.more table 5 1 [] false true true [(2,3)] [] (@Visit.call table 5 false 2 3 true [] 1 true (by decide +kernel) (@Visit.leave table 3 1 true true (by decide +kernel))) (Cell.idle true)))
theorem localValid : ∀ e ∈ es, Cell table (hist e.src) e.x (hist e.dst) e.y := by
  intro e he
  simp only [es,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13
  · exact cell14
  · exact cell15
  · exact cell16
  · exact cell17
  · exact cell18
  · exact cell19
  · exact cell20
  · exact cell21
  · exact cell22
  · exact cell23
  · exact cell24
  · exact cell25
  · exact cell26
  · exact cell27
  · exact cell28
  · exact cell29
  · exact cell30
  · exact cell31
  · exact cell32
  · exact cell33
  · exact cell34
  · exact cell35
  · exact cell36
  · exact cell37
  · exact cell38
  · exact cell39
def finals : List Nat := [0,20,23,21,24,13,11,3,2]
theorem zeroFinal : ∀ s ∈ finals, ∃ n out, Path es s (List.replicate n false) out 0 := by
  intro s hs
  simp only [finals,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,[],(Path.nil 0)⟩
  · exact ⟨1,[true],(Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0))⟩
  · exact ⟨2,[true,true],(Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0)))⟩
  · exact ⟨3,[true,true,true],(Path.cons (⟨21,false,true,23⟩ : Edge) (by decide +kernel) (Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0))))⟩
  · exact ⟨4,[true,true,true,true],(Path.cons (⟨24,false,true,21⟩ : Edge) (by decide +kernel) (Path.cons (⟨21,false,true,23⟩ : Edge) (by decide +kernel) (Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0)))))⟩
  · exact ⟨5,[true,true,true,true,true],(Path.cons (⟨13,false,true,24⟩ : Edge) (by decide +kernel) (Path.cons (⟨24,false,true,21⟩ : Edge) (by decide +kernel) (Path.cons (⟨21,false,true,23⟩ : Edge) (by decide +kernel) (Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0))))))⟩
  · exact ⟨6,[true,true,true,true,true,true],(Path.cons (⟨11,false,true,13⟩ : Edge) (by decide +kernel) (Path.cons (⟨13,false,true,24⟩ : Edge) (by decide +kernel) (Path.cons (⟨24,false,true,21⟩ : Edge) (by decide +kernel) (Path.cons (⟨21,false,true,23⟩ : Edge) (by decide +kernel) (Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0)))))))⟩
  · exact ⟨6,[true,true,true,true,true,true],(Path.cons (⟨3,false,true,13⟩ : Edge) (by decide +kernel) (Path.cons (⟨13,false,true,24⟩ : Edge) (by decide +kernel) (Path.cons (⟨24,false,true,21⟩ : Edge) (by decide +kernel) (Path.cons (⟨21,false,true,23⟩ : Edge) (by decide +kernel) (Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0)))))))⟩
  · exact ⟨7,[false,true,true,true,true,true,true],(Path.cons (⟨2,false,false,3⟩ : Edge) (by decide +kernel) (Path.cons (⟨3,false,true,13⟩ : Edge) (by decide +kernel) (Path.cons (⟨13,false,true,24⟩ : Edge) (by decide +kernel) (Path.cons (⟨24,false,true,21⟩ : Edge) (by decide +kernel) (Path.cons (⟨21,false,true,23⟩ : Edge) (by decide +kernel) (Path.cons (⟨23,false,true,20⟩ : Edge) (by decide +kernel) (Path.cons (⟨20,false,true,0⟩ : Edge) (by decide +kernel) (Path.nil 0))))))))⟩
def domains : List DomainRow := [⟨1,[1]⟩,⟨2,[10]⟩,⟨3,[4]⟩,⟨4,[6]⟩,⟨5,[21]⟩,⟨6,[11,19]⟩,⟨7,[14,20]⟩,⟨8,[2,4]⟩,⟨9,[3,5]⟩,⟨10,[6]⟩,⟨11,[10,13]⟩,⟨12,[21]⟩,⟨13,[4]⟩,⟨14,[11,19]⟩,⟨15,[6]⟩,⟨14,[12,13]⟩,⟨16,[21]⟩,⟨14,[24]⟩,⟨17,[10,23]⟩,⟨14,[21]⟩,⟨18,[14,20]⟩,⟨19,[4]⟩,⟨14,[10,23]⟩,⟨20,[2,4]⟩,⟨21,[6]⟩,⟨14,[14,20]⟩,⟨22,[6]⟩,⟨23,[21]⟩,⟨14,[0]⟩,⟨24,[21]⟩,⟨25,[10,23]⟩,⟨26,[11,19]⟩,⟨27,[14,20]⟩,⟨28,[14,20]⟩,⟨29,[0]⟩,⟨30,[2,4]⟩,⟨31,[0]⟩,⟨32,[3,5]⟩,⟨33,[6]⟩,⟨34,[0]⟩,⟨35,[10,13]⟩,⟨29,[21]⟩,⟨36,[0]⟩,⟨37,[4]⟩,⟨31,[10,23]⟩,⟨38,[0]⟩,⟨39,[6]⟩,⟨34,[4]⟩,⟨10,[0]⟩,⟨40,[21]⟩,⟨36,[6]⟩,⟨12,[0]⟩,⟨41,[10,23]⟩,⟨42,[11,19]⟩,⟨38,[21]⟩,⟨43,[14,20]⟩,⟨44,[4]⟩,⟨45,[14,20]⟩,⟨10,[11,19]⟩,⟨46,[0]⟩,⟨47,[2,4]⟩,⟨48,[6]⟩,⟨49,[0]⟩,⟨50,[2,4]⟩,⟨12,[14,20]⟩,⟨51,[0]⟩,⟨52,[6]⟩,⟨53,[21]⟩,⟨54,[0]⟩,⟨55,[3,5]⟩,⟨56,[6]⟩,⟨14,[2,4]⟩,⟨57,[0]⟩,⟨58,[21]⟩,⟨59,[10,23]⟩,⟨60,[11,19]⟩,⟨61,[0]⟩,⟨14,[10,13]⟩,⟨62,[0]⟩,⟨63,[21]⟩,⟨14,[3,5]⟩,⟨64,[0]⟩,⟨65,[10,23]⟩,⟨66,[11,19]⟩,⟨67,[14,20]⟩,⟨33,[14,20]⟩,⟨68,[0]⟩,⟨14,[14,24]⟩,⟨69,[0]⟩,⟨12,[11,19]⟩,⟨70,[0]⟩,⟨71,[14,20]⟩,⟨72,[4]⟩,⟨73,[14,20]⟩,⟨74,[2,4]⟩,⟨29,[2,4]⟩,⟨75,[0]⟩,⟨76,[0]⟩,⟨77,[0]⟩,⟨78,[2,4]⟩,⟨79,[6]⟩,⟨80,[0]⟩,⟨81,[2,4]⟩,⟨82,[6]⟩,⟨31,[3,5]⟩,⟨60,[0]⟩,⟨83,[6]⟩,⟨84,[21]⟩,⟨85,[0]⟩,⟨86,[3,5]⟩,⟨87,[6]⟩,⟨88,[21]⟩,⟨33,[0]⟩,⟨89,[21]⟩,⟨90,[10,23]⟩,⟨91,[0]⟩,⟨92,[10,13]⟩,⟨93,[0]⟩,⟨94,[21]⟩,⟨95,[10,23]⟩,⟨96,[10,23]⟩,⟨97,[11,19]⟩,⟨98,[14,20]⟩,⟨99,[0]⟩,⟨29,[14,24]⟩,⟨100,[0]⟩,⟨101,[11,19]⟩,⟨102,[14,20]⟩,⟨103,[14,20]⟩,⟨104,[4]⟩,⟨105,[14,20]⟩,⟨106,[2,4]⟩,⟨107,[0]⟩,⟨31,[21]⟩,⟨108,[0]⟩,⟨109,[12,13]⟩,⟨19,[2,4]⟩,⟨110,[2,4]⟩,⟨111,[6]⟩,⟨112,[2,4]⟩,⟨113,[6]⟩,⟨34,[11,19]⟩,⟨114,[0]⟩,⟨115,[7]⟩,⟨116,[6]⟩,⟨117,[21]⟩,⟨118,[3,5]⟩,⟨12,[6]⟩,⟨27,[21]⟩,⟨36,[14,20]⟩,⟨119,[0]⟩,⟨120,[9]⟩,⟨121,[21]⟩,⟨122,[10,23]⟩,⟨29,[10,23]⟩,⟨38,[2,4]⟩,⟨123,[0]⟩,⟨124,[25]⟩,⟨125,[10,23]⟩,⟨126,[14,20]⟩,⟨31,[14,20]⟩,⟨127,[0]⟩,⟨77,[22]⟩,⟨60,[15,17]⟩,⟨128,[14,20]⟩,⟨61,[4]⟩,⟨129,[2,4]⟩,⟨34,[2,4]⟩,⟨130,[0]⟩,⟨75,[16]⟩,⟨33,[16,18]⟩,⟨68,[6]⟩,⟨31,[6]⟩,⟨60,[7]⟩,⟨29,[2,7]⟩,⟨75,[21]⟩,⟨34,[21]⟩,⟨33,[9]⟩,⟨31,[3,8]⟩,⟨36,[11,19]⟩,⟨29,[25]⟩,⟨38,[14,20]⟩,⟨31,[22]⟩,⟨10,[2,4]⟩,⟨34,[7]⟩,⟨36,[9]⟩,⟨38,[25]⟩,⟨10,[15,17]⟩,⟨12,[16,18]⟩,⟨14,[2,7]⟩,⟨14,[3,8]⟩,⟨14,[13]⟩]
def images : List ImageRow := [⟨1,2,1⟩,⟨2,3,10⟩,⟨3,4,4⟩,⟨4,5,6⟩,⟨5,6,21⟩,⟨6,7,11⟩,⟨6,0,19⟩,⟨7,8,14⟩,⟨7,0,20⟩,⟨8,9,2⟩,⟨8,10,4⟩,⟨9,9,3⟩,⟨9,11,5⟩,⟨10,11,6⟩,⟨11,0,13⟩,⟨11,12,10⟩,⟨12,12,21⟩,⟨13,14,4⟩,⟨14,13,11⟩,⟨14,14,19⟩,⟨15,16,6⟩,⟨14,0,12⟩,⟨14,15,13⟩,⟨16,18,21⟩,⟨14,17,24⟩,⟨17,20,10⟩,⟨17,0,23⟩,⟨14,19,21⟩,⟨18,22,14⟩,⟨19,23,4⟩,⟨18,0,20⟩,⟨14,0,10⟩,⟨14,21,23⟩,⟨20,0,2⟩,⟨20,25,4⟩,⟨21,26,6⟩,⟨14,0,14⟩,⟨14,24,20⟩,⟨22,27,6⟩,⟨23,28,21⟩,⟨14,9,0⟩,⟨24,29,21⟩,⟨25,0,10⟩,⟨25,30,23⟩,⟨26,31,11⟩,⟨26,0,19⟩,⟨27,0,14⟩,⟨27,32,20⟩,⟨28,33,14⟩,⟨28,0,20⟩,⟨29,34,0⟩,⟨30,0,2⟩,⟨30,35,4⟩,⟨31,13,0⟩,⟨32,0,3⟩,⟨32,36,5⟩,⟨33,36,6⟩,⟨34,15,0⟩,⟨35,0,13⟩,⟨35,37,10⟩,⟨29,37,21⟩,⟨36,17,0⟩,⟨37,39,4⟩,⟨31,38,10⟩,⟨31,39,23⟩,⟨38,19,0⟩,⟨39,42,6⟩,⟨34,41,4⟩,⟨10,21,0⟩,⟨40,46,21⟩,⟨36,44,6⟩,⟨12,24,0⟩,⟨41,50,10⟩,⟨41,51,23⟩,⟨42,50,11⟩,⟨42,51,19⟩,⟨38,48,21⟩,⟨43,55,14⟩,⟨44,56,4⟩,⟨43,57,20⟩,⟨45,55,14⟩,⟨45,57,20⟩,⟨10,53,11⟩,⟨10,0,19⟩,⟨47,34,2⟩,⟨47,62,4⟩,⟨48,63,6⟩,⟨46,64,0⟩,⟨50,34,2⟩,⟨50,62,4⟩,⟨49,64,0⟩,⟨12,60,14⟩,⟨12,0,20⟩,⟨52,70,6⟩,⟨53,71,21⟩,⟨51,72,0⟩,⟨55,13,3⟩,⟨55,70,5⟩,⟨56,70,6⟩,⟨54,72,0⟩,⟨14,34,2⟩,⟨14,68,4⟩,⟨58,78,21⟩,⟨59,79,10⟩,⟨59,0,23⟩,⟨60,79,11⟩,⟨60,0,19⟩,⟨57,80,0⟩,⟨14,78,10⟩,⟨62,78,0⟩,⟨63,78,21⟩,⟨61,80,0⟩,⟨14,13,3⟩,⟨14,76,5⟩,⟨65,86,10⟩,⟨65,87,23⟩,⟨66,86,11⟩,⟨66,87,19⟩,⟨67,88,14⟩,⟨67,0,20⟩,⟨33,88,14⟩,⟨33,0,20⟩,⟨64,89,0⟩,⟨14,86,14⟩,⟨69,87,0⟩,⟨14,86,10⟩,⟨14,87,23⟩,⟨12,86,11⟩,⟨12,87,19⟩,⟨68,89,0⟩,⟨14,84,10⟩,⟨71,92,14⟩,⟨72,93,4⟩,⟨71,94,20⟩,⟨73,92,14⟩,⟨73,94,20⟩,⟨74,0,2⟩,⟨74,95,4⟩,⟨29,0,2⟩,⟨29,95,4⟩,⟨70,96,0⟩,⟨76,94,0⟩,⟨14,92,14⟩,⟨14,94,20⟩,⟨75,96,0⟩,⟨14,34,14⟩,⟨78,99,2⟩,⟨78,35,4⟩,⟨79,100,6⟩,⟨29,101,0⟩,⟨81,99,2⟩,⟨81,35,4⟩,⟨80,101,0⟩,⟨82,102,6⟩,⟨31,0,3⟩,⟨31,102,5⟩,⟨77,103,0⟩,⟨49,77,0⟩,⟨10,101,0⟩,⟨14,101,0⟩,⟨60,30,0⟩,⟨83,36,6⟩,⟨84,107,21⟩,⟨31,108,0⟩,⟨86,106,3⟩,⟨86,36,5⟩,⟨87,36,6⟩,⟨85,108,0⟩,⟨88,109,21⟩,⟨34,109,0⟩,⟨75,28,0⟩,⟨54,85,0⟩,⟨14,108,0⟩,⟨33,32,0⟩,⟨89,37,21⟩,⟨90,111,10⟩,⟨90,0,23⟩,⟨34,112,0⟩,⟨92,110,13⟩,⟨92,37,10⟩,⟨93,37,0⟩,⟨94,37,21⟩,⟨91,112,0⟩,⟨95,77,10⟩,⟨95,17,23⟩,⟨61,23,0⟩,⟨96,38,10⟩,⟨96,39,23⟩,⟨97,38,11⟩,⟨97,39,19⟩,⟨98,114,14⟩,⟨98,0,20⟩,⟨36,115,0⟩,⟨29,113,24⟩,⟨29,38,14⟩,⟨100,39,0⟩,⟨101,38,11⟩,⟨101,39,19⟩,⟨99,115,0⟩,⟨102,85,14⟩,⟨102,19,20⟩,⟨68,26,0⟩,⟨103,40,14⟩,⟨104,41,4⟩,⟨103,42,20⟩,⟨105,40,14⟩,⟨105,42,20⟩,⟨106,0,2⟩,⟨106,117,4⟩,⟨38,118,0⟩,⟨31,116,21⟩,⟨108,42,0⟩,⟨109,40,12⟩,⟨109,41,13⟩,⟨107,118,0⟩,⟨19,0,2⟩,⟨110,34,2⟩,⟨110,43,4⟩,⟨111,44,6⟩,⟨112,34,2⟩,⟨112,43,4⟩,⟨113,119,6⟩,⟨10,120,0⟩,⟨34,103,11⟩,⟨34,0,19⟩,⟨114,45,0⟩,⟨115,43,7⟩,⟨36,120,0⟩,⟨116,47,6⟩,⟨117,48,21⟩,⟨118,13,3⟩,⟨118,47,5⟩,⟨12,47,6⟩,⟨27,121,21⟩,⟨12,122,0⟩,⟨36,28,14⟩,⟨36,0,20⟩,⟨119,49,0⟩,⟨120,47,9⟩,⟨38,122,0⟩,⟨121,52,21⟩,⟨122,53,10⟩,⟨122,0,23⟩,⟨14,52,10⟩,⟨34,52,0⟩,⟨14,52,21⟩,⟨29,123,10⟩,⟨29,0,23⟩,⟨14,124,0⟩,⟨38,0,2⟩,⟨38,30,4⟩,⟨123,54,0⟩,⟨124,52,25⟩,⟨10,124,0⟩,⟨125,58,10⟩,⟨125,59,23⟩,⟨126,60,14⟩,⟨126,0,20⟩,⟨14,58,14⟩,⟨36,59,0⟩,⟨14,58,10⟩,⟨14,59,23⟩,⟨31,125,14⟩,⟨31,0,20⟩,⟨10,32,6⟩,⟨127,61,0⟩,⟨77,58,22⟩,⟨60,58,15⟩,⟨60,59,17⟩,⟨128,65,14⟩,⟨61,66,4⟩,⟨128,67,20⟩,⟨129,34,2⟩,⟨129,68,4⟩,⟨38,67,0⟩,⟨14,65,14⟩,⟨14,67,20⟩,⟨34,0,2⟩,⟨34,126,4⟩,⟨12,34,21⟩,⟨130,69,0⟩,⟨75,65,16⟩,⟨33,65,16⟩,⟨33,67,18⟩,⟨34,73,4⟩,⟨68,74,6⟩,⟨29,75,0⟩,⟨31,76,6⟩,⟨10,75,0⟩,⟨14,75,0⟩,⟨36,127,6⟩,⟨14,0,19⟩,⟨60,73,7⟩,⟨29,73,7⟩,⟨29,75,2⟩,⟨36,81,6⟩,⟨75,82,21⟩,⟨31,83,0⟩,⟨34,84,21⟩,⟨14,83,0⟩,⟨38,128,21⟩,⟨33,81,9⟩,⟨31,81,8⟩,⟨31,83,3⟩,⟨38,90,21⟩,⟨60,91,11⟩,⟨36,34,11⟩,⟨36,0,19⟩,⟨10,129,11⟩,⟨29,90,25⟩,⟨34,90,21⟩,⟨10,97,11⟩,⟨33,98,14⟩,⟨38,13,14⟩,⟨38,0,20⟩,⟨12,84,14⟩,⟨31,97,22⟩,⟨36,97,11⟩,⟨12,104,14⟩,⟨29,105,4⟩,⟨10,0,2⟩,⟨10,15,4⟩,⟨14,0,4⟩,⟨34,23,7⟩,⟨38,104,14⟩,⟨14,15,4⟩,⟨31,13,5⟩,⟨12,17,6⟩,⟨14,0,5⟩,⟨36,26,9⟩,⟨10,34,2⟩,⟨14,17,5⟩,⟨38,28,25⟩,⟨14,19,10⟩,⟨10,0,15⟩,⟨10,30,17⟩,⟨12,0,16⟩,⟨12,32,18⟩,⟨14,0,7⟩,⟨14,0,8⟩]
theorem domainChecked : domains.all (domainOK lang es finals domains) = true := by decide +kernel
theorem padChecked : ∀ s, lang.ok s = true → lang.ok (lang.step s false) = true :=
  pad_of_finite lang (by decide +kernel)
end Phase2

end BB6Coverage.Agent35.CrossingLeaf76
