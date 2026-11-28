import FastBiDFA
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.A1LC1RACompact
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA
namespace M80
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,16,6,17,7,0,8,0,9,0,10,0,11,18,12,0,13,0,14,0,15,0,1,19,2,0,3,0,4,0,5,0,1,20,2,21,3,22,4,23,5,24,0,0,0,0,0,0,0,0],#[[(false,0)],[(false,11),(false,16)],[(false,12),(false,17)],[(false,13),(false,18)],[(false,14),(false,19)],[(false,15),(false,20)],[(false,1)],[(false,2)],[(false,3)],[(false,4)],[(false,5)],[(false,6)],[(false,7)],[(false,8)],[(false,9)],[(false,10)],[(true,0)],[(true,1)],[(true,6)],[(true,11)],[(true,16)],[(true,17)],[(true,18)],[(true,19)],[(true,20)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,0,4,0,5,0,3],#[[(false,0)],[(true,0)],[(true,1)],[(true,2),(true,5)],[(true,3)],[(true,4)]]⟩
def row0 : Array Trie := #[(.branch (.branch (.branch .leaf .leaf) .empty) .empty),(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf)]
def row2 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.empty,.empty,.empty,.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row3 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty]
def row4 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.leaf,.leaf,.leaf,.empty,.empty,.empty,.leaf,.leaf,.empty,.empty,.empty,.empty]
def row5 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty]
def row6 : Array Trie := #[.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty,.empty]
def row7 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row8 : Array Trie := #[.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem row_checked0 : rowCheck table cert 0 false = true := by decide
theorem row_checked1 : rowCheck table cert 0 true = true := by decide
theorem row_checked2 : rowCheck table cert 1 false = true := by decide
theorem row_checked3 : rowCheck table cert 1 true = true := by decide
theorem row_checked4 : rowCheck table cert 2 false = true := by decide
theorem row_checked5 : rowCheck table cert 2 true = true := by decide
theorem row_checked6 : rowCheck table cert 3 false = true := by decide
theorem row_checked7 : rowCheck table cert 3 true = true := by decide
theorem row_checked8 : rowCheck table cert 4 false = true := by decide
theorem row_checked9 : rowCheck table cert 4 true = true := by decide
theorem row_checked10 : rowCheck table cert 5 false = true := by decide
theorem row_checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : check table cert = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact row_checked0
    · exact row_checked1
    · exact row_checked2
    · exact row_checked3
    · exact row_checked4
    · exact row_checked5
    · exact row_checked6
    · exact row_checked7
    · exact row_checked8
    · exact row_checked9
    · exact row_checked10
    · exact row_checked11
theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n
  exact ⟨z,hz⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
#print axioms live_all
end M80
namespace M81
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,false,2⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,4,2,0,3,0,1,0,1,5,1,0],#[[(false,0)],[(false,3),(false,4),(false,5)],[(false,1)],[(false,2)],[(true,0)],[(true,4)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,0,4,0,2],#[[(false,0)],[(true,0)],[(true,1),(true,4)],[(true,2)],[(true,3)]]⟩
def row0 : Array Trie := #[(.branch (.branch (.branch .leaf .leaf) .empty) (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch (.branch (.branch .empty .leaf) .leaf) .leaf)]
def row2 : Array Trie := #[.empty,.empty,.empty,.empty,.leaf,.empty]
def row3 : Array Trie := #[.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty]
def row4 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.leaf,.leaf,.leaf]
def row5 : Array Trie := #[.empty,.empty,.empty,(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty]
def row6 : Array Trie := #[.empty,(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf)]
def row7 : Array Trie := #[(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty,.empty,.empty,(.branch (.branch .empty .leaf) .empty),.empty]
def row8 : Array Trie := #[.empty,.leaf,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[.empty,(.branch (.branch (.branch .empty .leaf) .leaf) .leaf),.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,(.branch (.branch (.branch .leaf .leaf) .empty) (.branch .leaf .leaf)),.empty,.empty,.empty]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem row_checked0 : rowCheck table cert 0 false = true := by decide
theorem row_checked1 : rowCheck table cert 0 true = true := by decide
theorem row_checked2 : rowCheck table cert 1 false = true := by decide
theorem row_checked3 : rowCheck table cert 1 true = true := by decide
theorem row_checked4 : rowCheck table cert 2 false = true := by decide
theorem row_checked5 : rowCheck table cert 2 true = true := by decide
theorem row_checked6 : rowCheck table cert 3 false = true := by decide
theorem row_checked7 : rowCheck table cert 3 true = true := by decide
theorem row_checked8 : rowCheck table cert 4 false = true := by decide
theorem row_checked9 : rowCheck table cert 4 true = true := by decide
theorem row_checked10 : rowCheck table cert 5 false = true := by decide
theorem row_checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : check table cert = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact row_checked0
    · exact row_checked1
    · exact row_checked2
    · exact row_checked3
    · exact row_checked4
    · exact row_checked5
    · exact row_checked6
    · exact row_checked7
    · exact row_checked8
    · exact row_checked9
    · exact row_checked10
    · exact row_checked11
theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n
  exact ⟨z,hz⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
#print axioms live_all
end M81
namespace M82
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,16,6,17,7,0,8,0,9,0,10,0,11,18,12,0,13,0,14,0,15,0,1,19,2,0,3,0,4,0,5,0,1,20,2,21,3,22,4,23,5,24,0,0,0,0,0,0,0,0],#[[(false,0)],[(false,11),(false,16)],[(false,12),(false,17)],[(false,13),(false,18)],[(false,14),(false,19)],[(false,15),(false,20)],[(false,1)],[(false,2)],[(false,3)],[(false,4)],[(false,5)],[(false,6)],[(false,7)],[(false,8)],[(false,9)],[(false,10)],[(true,0)],[(true,1)],[(true,6)],[(true,11)],[(true,16)],[(true,17)],[(true,18)],[(true,19)],[(true,20)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,0,4,0,5,0,3],#[[(false,0)],[(true,0)],[(true,1)],[(true,2),(true,5)],[(true,3)],[(true,4)]]⟩
def row0 : Array Trie := #[(.branch (.branch (.branch .leaf .leaf) .empty) .empty),(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf)]
def row2 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row3 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty]
def row4 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.leaf,.leaf,.leaf,.empty,.empty,.leaf,.empty,.leaf,.empty,.empty,.empty,.empty]
def row5 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty]
def row6 : Array Trie := #[.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty,.empty]
def row7 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row8 : Array Trie := #[.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem row_checked0 : rowCheck table cert 0 false = true := by decide
theorem row_checked1 : rowCheck table cert 0 true = true := by decide
theorem row_checked2 : rowCheck table cert 1 false = true := by decide
theorem row_checked3 : rowCheck table cert 1 true = true := by decide
theorem row_checked4 : rowCheck table cert 2 false = true := by decide
theorem row_checked5 : rowCheck table cert 2 true = true := by decide
theorem row_checked6 : rowCheck table cert 3 false = true := by decide
theorem row_checked7 : rowCheck table cert 3 true = true := by decide
theorem row_checked8 : rowCheck table cert 4 false = true := by decide
theorem row_checked9 : rowCheck table cert 4 true = true := by decide
theorem row_checked10 : rowCheck table cert 5 false = true := by decide
theorem row_checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : check table cert = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact row_checked0
    · exact row_checked1
    · exact row_checked2
    · exact row_checked3
    · exact row_checked4
    · exact row_checked5
    · exact row_checked6
    · exact row_checked7
    · exact row_checked8
    · exact row_checked9
    · exact row_checked10
    · exact row_checked11
theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n
  exact ⟨z,hz⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
#print axioms live_all
end M82
namespace M83
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,5,3,0,0,0,4,0,1,0,1,6,2,0],#[[(false,0)],[(false,4),(false,5)],[(false,6)],[(false,1)],[(false,3)],[(true,0)],[(true,5)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,0,4,0,2],#[[(false,0)],[(true,0)],[(true,1),(true,4)],[(true,2)],[(true,3)]]⟩
def row0 : Array Trie := #[(.branch (.branch (.branch .leaf .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) .empty)]
def row2 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.leaf,.empty]
def row3 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty]
def row4 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.leaf]
def row5 : Array Trie := #[.empty,.empty,.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch .empty (.branch .empty .leaf)),.empty]
def row6 : Array Trie := #[.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.leaf,(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row7 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) .empty),.empty]
def row8 : Array Trie := #[.empty,.leaf,.empty,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[.empty,(.branch (.branch .empty .leaf) .empty),.empty,.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem row_checked0 : rowCheck table cert 0 false = true := by decide
theorem row_checked1 : rowCheck table cert 0 true = true := by decide
theorem row_checked2 : rowCheck table cert 1 false = true := by decide
theorem row_checked3 : rowCheck table cert 1 true = true := by decide
theorem row_checked4 : rowCheck table cert 2 false = true := by decide
theorem row_checked5 : rowCheck table cert 2 true = true := by decide
theorem row_checked6 : rowCheck table cert 3 false = true := by decide
theorem row_checked7 : rowCheck table cert 3 true = true := by decide
theorem row_checked8 : rowCheck table cert 4 false = true := by decide
theorem row_checked9 : rowCheck table cert 4 true = true := by decide
theorem row_checked10 : rowCheck table cert 5 false = true := by decide
theorem row_checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : check table cert = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact row_checked0
    · exact row_checked1
    · exact row_checked2
    · exact row_checked3
    · exact row_checked4
    · exact row_checked5
    · exact row_checked6
    · exact row_checked7
    · exact row_checked8
    · exact row_checked9
    · exact row_checked10
    · exact row_checked11
theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n
  exact ⟨z,hz⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
#print axioms live_all
end M83
namespace M84
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,4,2,0,3,0,1,0,1,5,1,0],#[[(false,0)],[(false,3),(false,4),(false,5)],[(false,1)],[(false,2)],[(true,0)],[(true,4)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,0,4,0,2],#[[(false,0)],[(true,0)],[(true,1),(true,4)],[(true,2)],[(true,3)]]⟩
def row0 : Array Trie := #[(.branch (.branch (.branch .leaf .leaf) .empty) (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch (.branch (.branch .empty .leaf) .leaf) .leaf)]
def row2 : Array Trie := #[.empty,.empty,.empty,.empty,.leaf,.empty]
def row3 : Array Trie := #[.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty]
def row4 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.leaf,.empty,.leaf]
def row5 : Array Trie := #[.empty,.empty,.empty,(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty]
def row6 : Array Trie := #[.empty,(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf)]
def row7 : Array Trie := #[(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty,.empty,.empty,(.branch (.branch .empty .leaf) .empty),.empty]
def row8 : Array Trie := #[.empty,.leaf,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[.empty,(.branch (.branch (.branch .empty .leaf) .leaf) .leaf),.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,(.branch (.branch (.branch .leaf .leaf) .empty) (.branch .leaf .leaf)),.empty,.empty,.empty]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem row_checked0 : rowCheck table cert 0 false = true := by decide
theorem row_checked1 : rowCheck table cert 0 true = true := by decide
theorem row_checked2 : rowCheck table cert 1 false = true := by decide
theorem row_checked3 : rowCheck table cert 1 true = true := by decide
theorem row_checked4 : rowCheck table cert 2 false = true := by decide
theorem row_checked5 : rowCheck table cert 2 true = true := by decide
theorem row_checked6 : rowCheck table cert 3 false = true := by decide
theorem row_checked7 : rowCheck table cert 3 true = true := by decide
theorem row_checked8 : rowCheck table cert 4 false = true := by decide
theorem row_checked9 : rowCheck table cert 4 true = true := by decide
theorem row_checked10 : rowCheck table cert 5 false = true := by decide
theorem row_checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : check table cert = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact row_checked0
    · exact row_checked1
    · exact row_checked2
    · exact row_checked3
    · exact row_checked4
    · exact row_checked5
    · exact row_checked6
    · exact row_checked7
    · exact row_checked8
    · exact row_checked9
    · exact row_checked10
    · exact row_checked11
theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n
  exact ⟨z,hz⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
#print axioms live_all
end M84
namespace M85
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,16,6,17,7,0,8,0,9,0,10,0,11,18,12,0,13,0,14,0,15,0,1,19,2,0,3,0,4,0,5,0,1,20,2,21,3,22,4,23,5,24,0,0,0,0,0,0,0,0],#[[(false,0)],[(false,11),(false,16)],[(false,12),(false,17)],[(false,13),(false,18)],[(false,14),(false,19)],[(false,15),(false,20)],[(false,1)],[(false,2)],[(false,3)],[(false,4)],[(false,5)],[(false,6)],[(false,7)],[(false,8)],[(false,9)],[(false,10)],[(true,0)],[(true,1)],[(true,6)],[(true,11)],[(true,16)],[(true,17)],[(true,18)],[(true,19)],[(true,20)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,0,4,0,5,0,3],#[[(false,0)],[(true,0)],[(true,1)],[(true,2),(true,5)],[(true,3)],[(true,4)]]⟩
def row0 : Array Trie := #[(.branch (.branch (.branch .leaf .leaf) .empty) .empty),(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf)]
def row2 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row3 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty]
def row4 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.leaf,.leaf,.leaf,.leaf,.empty,.leaf,.empty,.empty,.leaf,.empty,.empty,.empty,.empty]
def row5 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty]
def row6 : Array Trie := #[.empty,.empty,(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty,.empty]
def row7 : Array Trie := #[(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row8 : Array Trie := #[.empty,.leaf,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch (.branch (.branch .empty .leaf) .empty) .leaf),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch (.branch .empty .leaf) .empty) .leaf),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem row_checked0 : rowCheck table cert 0 false = true := by decide
theorem row_checked1 : rowCheck table cert 0 true = true := by decide
theorem row_checked2 : rowCheck table cert 1 false = true := by decide
theorem row_checked3 : rowCheck table cert 1 true = true := by decide
theorem row_checked4 : rowCheck table cert 2 false = true := by decide
theorem row_checked5 : rowCheck table cert 2 true = true := by decide
theorem row_checked6 : rowCheck table cert 3 false = true := by decide
theorem row_checked7 : rowCheck table cert 3 true = true := by decide
theorem row_checked8 : rowCheck table cert 4 false = true := by decide
theorem row_checked9 : rowCheck table cert 4 true = true := by decide
theorem row_checked10 : rowCheck table cert 5 false = true := by decide
theorem row_checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : check table cert = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact row_checked0
    · exact row_checked1
    · exact row_checked2
    · exact row_checked3
    · exact row_checked4
    · exact row_checked5
    · exact row_checked6
    · exact row_checked7
    · exact row_checked8
    · exact row_checked9
    · exact row_checked10
    · exact row_checked11
theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n
  exact ⟨z,hz⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
#print axioms live_all
end M85
end BB6.Agent19Raw40.A1LC1RACompact
