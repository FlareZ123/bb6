import Raw44Cross76Table
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent35.CrossingLeaf76
open BB6Coverage Agent35.CrossingHistory Agent35.CrossingRegular Agent35.ScanInvariant Agent35.CrossingPackedFrontier

namespace Phase0
def lang : DFA := ⟨#[(0,0),(2,0),(3,0),(0,4),(0,5),(0,6),(7,0),(8,0),(9,10),(9,0),(0,11),(0,12),(13,14),(0,15),(0,16),(0,17),(0,18),(0,19),(20,0),(0,21),(22,23),(0,24),(0,25),(0,26),(0,9),(0,27),(0,28),(0,29),(0,30),(31,0),(0,32),(33,0),(0,34),(0,35),(13,0),(0,36),(0,37),(38,39),(40,41),(0,42),(34,43),(0,44),(45,46),(0,47),(0,48),(49,0),(50,51),(0,52),(53,0),(0,54),(55,56),(0,57),(58,59),(60,0),(0,61),(34,62),(0,63),(0,64),(65,66),(0,67),(34,68),(0,69),(0,70),(0,71),(72,0),(0,73),(0,74),(0,75),(0,76),(77,0),(0,78),(79,0),(0,80),(0,81),(0,82),(83,24),(0,84),(85,0),(86,87),(88,0),(0,89),(0,90),(91,0),(9,15),(34,0),(0,23),(92,93),(0,94),(0,95),(0,96),(97,0),(98,0),(99,35),(0,100),(77,101),(0,102),(103,30),(104,23),(0,105),(106,0),(0,107),(108,24),(0,109),(28,0),(34,15),(0,13),(0,110),(111,0),(9,112),(77,17),(0,113),(114,0),(0,115),(0,116),(0,117),(0,118),(103,0),(0,119),(77,120),(0,121),(0,122),(123,0),(0,124),(125,0),(9,24),(0,126),(0,127),(0,128),(129,0),(84,0)],#[false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false]⟩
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
def domains : List DomainRow := [⟨1,[1]⟩,⟨2,[10]⟩,⟨3,[14]⟩,⟨4,[2,4]⟩,⟨5,[6]⟩,⟨6,[21]⟩,⟨7,[10,23]⟩,⟨8,[14,20]⟩,⟨9,[0]⟩,⟨10,[2,4]⟩,⟨11,[6]⟩,⟨12,[21]⟩,⟨13,[10,23]⟩,⟨14,[11,19]⟩,⟨15,[4]⟩,⟨16,[14,20]⟩,⟨17,[6]⟩,⟨18,[2,4]⟩,⟨19,[21]⟩,⟨20,[3,5]⟩,⟨21,[11,19]⟩,⟨22,[10,13]⟩,⟨23,[0]⟩,⟨24,[14,20]⟩,⟨25,[4]⟩,⟨26,[0]⟩,⟨9,[2,4]⟩,⟨27,[6]⟩,⟨28,[0]⟩,⟨9,[3,5]⟩,⟨29,[21]⟩,⟨30,[0]⟩,⟨9,[10,13]⟩,⟨31,[10,23]⟩,⟨32,[0]⟩,⟨9,[14,24]⟩,⟨33,[14,20]⟩,⟨34,[0]⟩,⟨9,[21]⟩,⟨35,[2,4]⟩,⟨13,[0]⟩,⟨9,[10,23]⟩,⟨36,[6]⟩,⟨15,[0]⟩,⟨9,[14,20]⟩,⟨37,[21]⟩,⟨17,[0]⟩,⟨38,[10,23]⟩,⟨39,[11,19]⟩,⟨19,[0]⟩,⟨40,[14,20]⟩,⟨41,[4]⟩,⟨42,[14,20]⟩,⟨21,[0]⟩,⟨43,[2,4]⟩,⟨44,[6]⟩,⟨45,[0]⟩,⟨46,[2,4]⟩,⟨24,[0]⟩,⟨47,[6]⟩,⟨48,[21]⟩,⟨49,[0]⟩,⟨50,[3,5]⟩,⟨51,[6]⟩,⟨52,[21]⟩,⟨53,[10,23]⟩,⟨54,[0]⟩,⟨55,[10,13]⟩,⟨56,[0]⟩,⟨57,[21]⟩,⟨58,[10,23]⟩,⟨59,[11,19]⟩,⟨60,[14,20]⟩,⟨61,[0]⟩,⟨34,[14,24]⟩,⟨62,[4]⟩,⟨63,[0]⟩,⟨64,[11,19]⟩,⟨65,[14,20]⟩,⟨66,[4]⟩,⟨67,[14,20]⟩,⟨68,[2,4]⟩,⟨69,[0]⟩,⟨13,[21]⟩,⟨70,[6]⟩,⟨71,[0]⟩,⟨72,[12,13]⟩,⟨73,[2,4]⟩,⟨74,[6]⟩,⟨75,[2,4]⟩,⟨76,[6]⟩,⟨77,[0]⟩,⟨15,[11,19]⟩,⟨78,[21]⟩,⟨79,[0]⟩,⟨80,[7]⟩,⟨81,[6]⟩,⟨82,[21]⟩,⟨83,[3,5]⟩,⟨24,[6]⟩,⟨84,[21]⟩,⟨85,[0]⟩,⟨17,[14,20]⟩,⟨86,[10,23]⟩,⟨87,[11,19]⟩,⟨88,[0]⟩,⟨89,[9]⟩,⟨90,[21]⟩,⟨91,[10,23]⟩,⟨34,[10,23]⟩,⟨19,[2,4]⟩,⟨92,[14,20]⟩,⟨93,[4]⟩,⟨94,[14,20]⟩,⟨95,[0]⟩,⟨96,[25]⟩,⟨97,[10,23]⟩,⟨98,[14,20]⟩,⟨13,[14,20]⟩,⟨21,[6]⟩,⟨99,[0]⟩,⟨100,[6]⟩,⟨101,[2,4]⟩,⟨102,[0]⟩,⟨103,[22]⟩,⟨30,[15,17]⟩,⟨104,[14,20]⟩,⟨23,[4]⟩,⟨105,[2,4]⟩,⟨15,[2,4]⟩,⟨24,[21]⟩,⟨106,[0]⟩,⟨107,[21]⟩,⟨108,[3,5]⟩,⟨109,[0]⟩,⟨28,[16]⟩,⟨32,[16,18]⟩,⟨26,[6]⟩,⟨13,[6]⟩,⟨9,[11,19]⟩,⟨110,[0]⟩,⟨111,[10,23]⟩,⟨112,[0]⟩,⟨30,[7]⟩,⟨34,[2,7]⟩,⟨28,[21]⟩,⟨15,[21]⟩,⟨9,[12,13]⟩,⟨113,[0]⟩,⟨114,[14,20]⟩,⟨115,[0]⟩,⟨32,[9]⟩,⟨13,[3,8]⟩,⟨30,[11,19]⟩,⟨17,[11,19]⟩,⟨9,[24]⟩,⟨116,[0]⟩,⟨117,[2,4]⟩,⟨118,[0]⟩,⟨34,[25]⟩,⟨32,[14,20]⟩,⟨19,[14,20]⟩,⟨103,[0]⟩,⟨119,[6]⟩,⟨120,[0]⟩,⟨13,[22]⟩,⟨34,[2,4]⟩,⟨21,[2,4]⟩,⟨121,[21]⟩,⟨122,[0]⟩,⟨15,[7]⟩,⟨13,[3,5]⟩,⟨123,[10,23]⟩,⟨124,[0]⟩,⟨17,[9]⟩,⟨125,[14,20]⟩,⟨19,[25]⟩,⟨126,[2,4]⟩,⟨21,[15,17]⟩,⟨127,[6]⟩,⟨24,[16,18]⟩,⟨128,[21]⟩,⟨9,[2,7]⟩,⟨129,[10,23]⟩,⟨9,[3,8]⟩,⟨84,[14,20]⟩,⟨9,[13]⟩]
def images : List ImageRow := [⟨1,2,1⟩,⟨2,3,10⟩,⟨3,4,14⟩,⟨4,0,2⟩,⟨4,5,4⟩,⟨5,6,6⟩,⟨6,7,21⟩,⟨7,8,10⟩,⟨7,9,23⟩,⟨8,10,14⟩,⟨8,11,20⟩,⟨10,0,2⟩,⟨10,12,4⟩,⟨9,13,0⟩,⟨11,14,6⟩,⟨12,15,21⟩,⟨13,16,10⟩,⟨13,0,23⟩,⟨14,16,11⟩,⟨14,0,19⟩,⟨15,18,4⟩,⟨16,17,14⟩,⟨16,0,20⟩,⟨17,20,6⟩,⟨18,0,2⟩,⟨18,19,4⟩,⟨19,22,21⟩,⟨20,0,3⟩,⟨20,21,5⟩,⟨21,24,11⟩,⟨21,0,19⟩,⟨22,0,13⟩,⟨22,23,10⟩,⟨23,23,0⟩,⟨24,26,14⟩,⟨24,0,20⟩,⟨25,25,4⟩,⟨26,25,0⟩,⟨9,28,2⟩,⟨9,0,4⟩,⟨27,27,6⟩,⟨28,27,0⟩,⟨9,30,3⟩,⟨9,0,5⟩,⟨29,29,21⟩,⟨30,29,0⟩,⟨9,33,13⟩,⟨9,0,10⟩,⟨31,31,10⟩,⟨31,32,23⟩,⟨32,32,0⟩,⟨9,35,24⟩,⟨9,0,14⟩,⟨33,34,14⟩,⟨33,28,20⟩,⟨34,28,0⟩,⟨9,37,21⟩,⟨35,0,2⟩,⟨35,36,4⟩,⟨13,30,0⟩,⟨9,9,23⟩,⟨36,38,6⟩,⟨15,33,0⟩,⟨9,11,20⟩,⟨37,39,21⟩,⟨17,35,0⟩,⟨38,40,10⟩,⟨38,41,23⟩,⟨39,40,11⟩,⟨39,41,19⟩,⟨19,37,0⟩,⟨40,42,14⟩,⟨41,43,4⟩,⟨40,44,20⟩,⟨42,42,14⟩,⟨42,44,20⟩,⟨21,9,0⟩,⟨43,45,2⟩,⟨43,46,4⟩,⟨44,47,6⟩,⟨34,48,0⟩,⟨46,45,2⟩,⟨46,46,4⟩,⟨45,48,0⟩,⟨24,11,0⟩,⟨47,50,6⟩,⟨48,51,21⟩,⟨13,52,0⟩,⟨50,49,3⟩,⟨50,50,5⟩,⟨51,50,6⟩,⟨49,52,0⟩,⟨52,55,21⟩,⟨53,56,10⟩,⟨53,57,23⟩,⟨15,58,0⟩,⟨55,54,13⟩,⟨55,55,10⟩,⟨56,55,0⟩,⟨57,55,21⟩,⟨54,58,0⟩,⟨58,61,10⟩,⟨58,62,23⟩,⟨59,61,11⟩,⟨59,62,19⟩,⟨60,63,14⟩,⟨60,32,20⟩,⟨17,64,0⟩,⟨34,60,24⟩,⟨34,61,14⟩,⟨62,62,4⟩,⟨63,62,0⟩,⟨64,61,11⟩,⟨64,62,19⟩,⟨61,64,0⟩,⟨65,66,14⟩,⟨66,67,4⟩,⟨65,68,20⟩,⟨67,66,14⟩,⟨67,68,20⟩,⟨68,0,2⟩,⟨68,69,4⟩,⟨19,70,0⟩,⟨13,65,21⟩,⟨70,68,6⟩,⟨71,68,0⟩,⟨72,66,12⟩,⟨72,67,13⟩,⟨69,70,0⟩,⟨73,28,2⟩,⟨73,72,4⟩,⟨74,73,6⟩,⟨75,28,2⟩,⟨75,72,4⟩,⟨76,76,6⟩,⟨15,71,11⟩,⟨15,0,19⟩,⟨78,75,21⟩,⟨79,74,0⟩,⟨80,72,7⟩,⟨77,77,0⟩,⟨81,79,6⟩,⟨82,80,21⟩,⟨83,30,3⟩,⟨83,79,5⟩,⟨24,79,6⟩,⟨84,84,21⟩,⟨17,78,14⟩,⟨17,0,20⟩,⟨86,82,10⟩,⟨86,83,23⟩,⟨87,82,11⟩,⟨87,83,19⟩,⟨88,81,0⟩,⟨89,79,9⟩,⟨85,85,0⟩,⟨90,86,21⟩,⟨91,87,10⟩,⟨91,0,23⟩,⟨9,86,10⟩,⟨15,86,0⟩,⟨9,86,21⟩,⟨34,92,10⟩,⟨34,0,23⟩,⟨19,0,2⟩,⟨19,57,4⟩,⟨92,89,14⟩,⟨93,90,4⟩,⟨92,91,20⟩,⟨94,89,14⟩,⟨94,91,20⟩,⟨95,88,0⟩,⟨96,86,25⟩,⟨23,93,0⟩,⟨97,94,10⟩,⟨97,95,23⟩,⟨98,96,14⟩,⟨98,0,20⟩,⟨9,94,14⟩,⟨17,95,0⟩,⟨9,94,10⟩,⟨9,95,23⟩,⟨13,101,14⟩,⟨13,0,20⟩,⟨21,32,6⟩,⟨35,28,2⟩,⟨35,98,4⟩,⟨100,99,6⟩,⟨99,100,0⟩,⟨101,28,2⟩,⟨101,98,4⟩,⟨77,100,0⟩,⟨102,97,0⟩,⟨103,94,22⟩,⟨30,94,15⟩,⟨30,95,17⟩,⟨26,102,0⟩,⟨104,103,14⟩,⟨23,104,4⟩,⟨104,105,20⟩,⟨105,0,2⟩,⟨105,106,4⟩,⟨19,105,0⟩,⟨9,103,14⟩,⟨9,105,20⟩,⟨15,0,2⟩,⟨24,28,21⟩,⟨36,108,6⟩,⟨107,109,21⟩,⟨106,110,0⟩,⟨108,30,3⟩,⟨108,108,5⟩,⟨24,108,6⟩,⟨85,110,0⟩,⟨109,107,0⟩,⟨28,103,16⟩,⟨32,103,16⟩,⟨32,105,18⟩,⟨28,78,0⟩,⟨15,111,4⟩,⟨26,112,6⟩,⟨34,113,0⟩,⟨13,114,6⟩,⟨21,113,0⟩,⟨9,113,0⟩,⟨9,30,11⟩,⟨9,0,19⟩,⟨37,115,21⟩,⟨111,116,10⟩,⟨111,0,23⟩,⟨110,117,0⟩,⟨9,115,10⟩,⟨112,115,0⟩,⟨9,115,21⟩,⟨23,117,0⟩,⟨30,111,7⟩,⟨34,111,7⟩,⟨34,113,2⟩,⟨30,57,0⟩,⟨17,118,6⟩,⟨28,119,21⟩,⟨13,120,0⟩,⟨15,26,21⟩,⟨9,120,0⟩,⟨9,0,12⟩,⟨38,121,23⟩,⟨39,121,19⟩,⟨114,122,14⟩,⟨114,0,20⟩,⟨113,123,0⟩,⟨9,40,14⟩,⟨115,121,0⟩,⟨9,40,10⟩,⟨9,121,23⟩,⟨26,123,0⟩,⟨32,118,9⟩,⟨13,118,8⟩,⟨13,120,3⟩,⟨19,124,21⟩,⟨30,125,11⟩,⟨30,0,19⟩,⟨17,28,11⟩,⟨17,0,19⟩,⟨40,126,20⟩,⟨42,126,20⟩,⟨117,0,2⟩,⟨117,127,4⟩,⟨116,128,0⟩,⟨118,126,0⟩,⟨9,42,14⟩,⟨9,126,20⟩,⟨28,128,0⟩,⟨34,124,25⟩,⟨15,124,21⟩,⟨21,129,11⟩,⟨32,130,14⟩,⟨32,0,20⟩,⟨19,30,14⟩,⟨19,0,20⟩,⟨119,131,6⟩,⟨103,71,0⟩,⟨120,48,0⟩,⟨9,48,0⟩,⟨13,129,22⟩,⟨17,129,11⟩,⟨24,132,14⟩,⟨34,0,2⟩,⟨34,133,4⟩,⟨21,0,2⟩,⟨21,33,4⟩,⟨121,134,21⟩,⟨122,53,0⟩,⟨9,52,0⟩,⟨15,93,7⟩,⟨19,132,14⟩,⟨9,33,4⟩,⟨13,0,3⟩,⟨13,30,5⟩,⟨24,35,6⟩,⟨123,77,10⟩,⟨123,0,23⟩,⟨124,59,0⟩,⟨17,102,9⟩,⟨21,28,2⟩,⟨9,35,5⟩,⟨125,85,14⟩,⟨125,0,20⟩,⟨19,78,25⟩,⟨9,37,10⟩,⟨126,0,2⟩,⟨126,93,4⟩,⟨21,0,15⟩,⟨21,57,17⟩,⟨127,102,6⟩,⟨24,0,16⟩,⟨24,32,18⟩,⟨128,78,21⟩,⟨9,0,7⟩,⟨129,0,10⟩,⟨129,57,23⟩,⟨9,0,8⟩,⟨84,0,14⟩,⟨84,32,20⟩]
theorem domainChecked : domains.all (domainOK lang es finals domains) = true := by decide +kernel
theorem padChecked : ∀ s, lang.ok s = true → lang.ok (lang.step s false) = true :=
  pad_of_finite lang (by decide +kernel)
end Phase0

end BB6Coverage.Agent35.CrossingLeaf76
