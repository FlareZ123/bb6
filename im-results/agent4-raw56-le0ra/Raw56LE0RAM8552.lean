import FastBiDFA
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA
namespace M8552
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,1,0,2,3,4,9,0,6,5,0,14,7,0,8,0,18,0,10,0,11,0,12,0,13,0,19,0,0,15,0,16,0,17,0,1,20,0,21,0,22,0,3,0,23,0,24,0,6,0],#[[(false,0)],[(true,0),(true,17)],[(true,1)],[(false,2),(false,21)],[(true,2)],[(true,4)],[(false,4),(false,24)],[(false,6)],[(false,7)],[(false,3)],[(false,9)],[(false,10)],[(false,11)],[(false,12)],[(true,5)],[(true,14)],[(true,15)],[(true,16)],[(false,8)],[(false,13)],[(false,18)],[(false,19)],[(false,20)],[(false,22)],[(false,23)]]⟩
def rightGraph : Graph := ⟨#[0,1,0,2,0,3,4,5,11,0,0,6,7,8,4,25,0,9,0,10,4,1,12,20,13,0,14,19,15,17,16,0,7,0,0,18,0,7,0,0,0,21,0,22,0,23,0,24,7,30,0,26,0,27,0,28,0,29,0,17,0,31,0,32,0,20],#[[(false,0)],[(true,0),(true,10)],[(true,1)],[(true,2)],[(false,3),(false,7),(false,10)],[(true,3)],[(true,5)],[(false,6),(false,16),(false,24),(true,18)],[(true,6)],[(true,8)],[(true,9)],[(false,4)],[(false,11)],[(false,12)],[(false,13)],[(false,14)],[(false,15)],[(true,14),(true,29)],[(true,17)],[(true,13)],[(true,11),(true,32)],[(true,20)],[(true,21)],[(true,22)],[(true,23)],[(true,7)],[(true,25)],[(true,26)],[(true,27)],[(true,28)],[(true,24)],[(true,30)],[(true,31)]]⟩
def row0 : Array Trie := #[(.branch (.branch .leaf (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch .leaf .leaf))),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row1 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row2 : Array Trie := #[.empty,(.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch .empty .leaf)) .empty),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row3 : Array Trie := #[.empty,(.branch (.branch .empty (.branch (.branch (.branch .leaf .leaf) .empty) .empty)) (.branch (.branch (.branch .empty .leaf) .empty) .empty)),.empty,.empty,(.branch (.branch .leaf (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch .empty (.branch (.branch .leaf (.branch .empty .leaf)) .empty))),.empty,(.branch .empty (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .leaf) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row4 : Array Trie := #[.empty,.empty,(.branch .leaf (.branch .empty (.branch .empty (.branch .empty .leaf)))),.empty,.empty,.empty,.empty,(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) .empty),.empty,.empty,.empty,.empty,(.branch (.branch (.branch .leaf .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row5 : Array Trie := #[.empty,.empty,(.branch .empty (.branch (.branch .empty .leaf) (.branch .empty (.branch (.branch .empty .leaf) .empty)))),(.branch (.branch .empty (.branch .empty (.branch (.branch .empty .leaf) .empty))) (.branch .empty .leaf)),(.branch .empty (.branch .leaf (.branch (.branch (.branch .empty .leaf) .empty) .empty))),.empty,(.branch (.branch .leaf (.branch (.branch .empty .leaf) .empty)) (.branch (.branch .empty (.branch .empty .leaf)) .empty)),(.branch .empty (.branch (.branch (.branch .empty .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch .empty .leaf) (.branch (.branch .empty (.branch (.branch .empty .leaf) .empty)) .empty)),(.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .empty)) .empty) .leaf),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch (.branch .empty .leaf) .empty))),(.branch .empty (.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch .empty (.branch .empty .leaf))))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty),.empty,.empty,.empty,.empty,(.branch (.branch .empty (.branch .empty .leaf)) .empty),(.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch .empty .leaf)) .empty),(.branch .empty (.branch (.branch .empty .leaf) .empty)),(.branch .empty (.branch (.branch .empty .leaf) (.branch .empty (.branch (.branch .empty .leaf) .empty)))),(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row6 : Array Trie := #[.empty,.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)),(.branch (.branch .leaf (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty)),(.branch (.branch .empty (.branch .empty (.branch (.branch .empty .leaf) .empty))) (.branch .empty .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch (.branch .empty (.branch (.branch .empty .leaf) .empty)) .empty)),(.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .empty)) .empty) .leaf),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty) (.branch (.branch (.branch .empty .leaf) .leaf) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch .empty (.branch (.branch .leaf (.branch .empty .leaf)) .empty))),(.branch (.branch .empty (.branch (.branch .leaf (.branch .empty .leaf)) .leaf)) .empty),(.branch .empty (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .leaf) .empty)),(.branch (.branch .leaf (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch .leaf .leaf))),.empty,.empty,.empty,.empty,(.branch .empty (.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch .empty (.branch .empty .leaf))))),(.branch (.branch .empty (.branch (.branch (.branch .leaf .leaf) .empty) .empty)) (.branch (.branch (.branch .empty .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)),(.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch .empty .leaf)) .empty),(.branch .empty (.branch (.branch .empty .leaf) (.branch .empty (.branch (.branch .empty .leaf) .empty)))),(.branch (.branch .empty (.branch .empty (.branch (.branch .empty .leaf) .empty))) (.branch .empty .leaf))]
def row7 : Array Trie := #[.empty,(.branch (.branch .empty (.branch (.branch (.branch .leaf .leaf) .empty) .empty)) (.branch (.branch (.branch .empty .leaf) .empty) .empty)),(.branch .empty (.branch (.branch .empty .leaf) (.branch .empty (.branch (.branch .empty .leaf) .empty)))),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row8 : Array Trie := #[(.branch (.branch (.branch .empty .leaf) .empty) .empty),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[(.branch (.branch .empty (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch .leaf .leaf))),(.branch (.branch (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty) (.branch .empty .leaf)) .empty),(.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))),.empty,(.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty),(.branch .empty (.branch (.branch .empty (.branch .empty .leaf)) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),(.branch .empty (.branch .empty (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch .empty (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch .leaf .leaf))),.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row10 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,(.branch .leaf (.branch (.branch .empty (.branch .empty .leaf)) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[.empty,.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)),.empty,.empty,(.branch (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty) (.branch (.branch (.branch .empty .leaf) .leaf) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch .empty (.branch (.branch .leaf (.branch .empty .leaf)) .leaf)) .empty),.empty,(.branch (.branch .leaf (.branch (.branch .empty .leaf) .empty)) (.branch .empty (.branch .leaf .leaf))),.empty,.empty,.empty,.empty,.empty,.empty,.empty]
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
end M8552
end BB6.Agent4Raw56LE0RA
