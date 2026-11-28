import FastBiDFA
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.A1LC1RACompact
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA
namespace M13
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,1,2,3,0,0,4,5,0,0,0,7,0,0,6,7],#[[(false,0)],[(true,0)],[(false,1)],[(true,1)],[(false,3)],[(true,3)],[(false,7)],[(true,5),(true,7)]]⟩
def rightGraph : Graph := ⟨#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],#[[(false,0),(false,8)],[(true,0),(true,8)],[(false,1),(false,9)],[(true,1),(true,9)],[(false,2),(false,10)],[(true,2),(true,10)],[(false,3),(false,11)],[(true,3),(true,11)],[(false,4),(false,12)],[(true,4),(true,12)],[(false,5),(false,13)],[(true,5),(true,13)],[(false,6),(false,14)],[(true,6),(true,14)],[(false,7),(false,15)],[(true,7),(true,15)]]⟩
def row0 : Array Trie := #[(.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,.empty,.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row1 : Array Trie := #[(.branch .empty (.branch .empty (.branch .empty .leaf))),.empty,.empty,(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row2 : Array Trie := #[(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),.empty,(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,.empty,.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row3 : Array Trie := #[(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) .empty),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,.empty,.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row4 : Array Trie := #[(.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) .empty),.empty,.empty,.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row5 : Array Trie := #[.empty,(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row6 : Array Trie := #[.empty,(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row7 : Array Trie := #[(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),.empty,.empty,(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]
def row8 : Array Trie := #[.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row9 : Array Trie := #[(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) .empty),(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty)]
def row10 : Array Trie := #[(.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .empty .leaf) .empty)) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty)),.empty,.empty,.empty,.empty,.empty,.empty,.empty]
def row11 : Array Trie := #[(.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty))]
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
end M13
end BB6.Agent19Raw40.A1LC1RACompact
