import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace M18
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 2, 13, 24, 17, 6, 21, 19, 18, 2]
def graph0 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,3,6,4,1,5,1,0,0,0,1],#[[(false,0)],[(true,0),(true,3),(true,4),(true,6)],[(true,1)],[(false,2)],[(false,3)],[(false,4)],[(true,2)]]⟩
def graph1 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,0,3,0,1],#[[(false,0)],[(true,0),(true,3)],[(true,1)],[(true,2)]]⟩
def row0 : Array BB6.Agent1NGram.Trie := #[(.branch .leaf .leaf),.empty,(.branch .empty .leaf),(.branch .empty .leaf),(.branch .empty .leaf)]
def row1 : Array BB6.Agent1NGram.Trie := #[(.branch .empty .leaf),.empty,(.branch .empty .leaf),(.branch .empty .leaf),(.branch .empty .leaf),.empty,(.branch .empty .leaf)]
def row2 : Array BB6.Agent1NGram.Trie := #[.empty,.leaf]
def row3 : Array BB6.Agent1NGram.Trie := #[(.branch .empty (.branch .empty .leaf)),(.branch .leaf (.branch .empty .leaf)),.empty,(.branch .empty (.branch .empty .leaf)),(.branch .empty (.branch .empty .leaf)),.empty,(.branch .leaf (.branch .empty .leaf))]
def row4 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf]
def row5 : Array BB6.Agent1NGram.Trie := #[]
def row6 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) .empty),.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .leaf .leaf) .empty)]
def row7 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) .empty)]
def row8 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,(.branch .leaf .leaf),.empty,(.branch .leaf .leaf)]
def row9 : Array BB6.Agent1NGram.Trie := #[(.branch .empty .leaf),(.branch .leaf (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf),.empty,(.branch .empty .leaf)]
def row10 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf,.empty,.leaf]
def row11 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,(.branch .leaf (.branch .empty .leaf)),.empty,(.branch .leaf (.branch .empty .leaf))]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨graph0,graph1,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent32FastBiDFA.never table cert checked m hm)
end M18
namespace M21
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 2, 13, 24, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M21
namespace M24
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 2, 13, 24, 17, 22, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M24
namespace M19
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 2, 13, 24, 17, 7, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M19
namespace M25
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 2, 13, 24, 17, 23, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M25
namespace M41
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 6, 13, 1, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M41
namespace M174
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 14, 13, 24, 17, 23, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M174
namespace M265
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 22, 13, 24, 17, 14, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.leaf,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M265
namespace M266
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 22, 13, 24, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M266
namespace M267
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 22, 13, 24, 17, 23, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M267
namespace M263
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 22, 13, 9, 17, 0, 21, 24, 18, 2]
def graph0 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,3,1,3,1],#[[(false,0)],[(true,0),(true,2),(true,3)],[(true,1)],[(false,2),(false,3)]]⟩
def graph1 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,3,2,3,1,4,1,0,0],#[[(false,0)],[(true,0),(true,2),(true,3)],[(true,1)],[(false,1),(false,2)],[(false,3)]]⟩
def row0 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.empty,(.branch (.branch (.branch .leaf .leaf) .leaf) (.branch .leaf .leaf)),(.branch (.branch (.branch .leaf .leaf) .leaf) (.branch .leaf .leaf))]
def row1 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf))]
def row2 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]
def row3 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]
def row4 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,(.branch (.branch .leaf .leaf) .leaf),(.branch (.branch .leaf .leaf) .leaf)]
def row5 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]
def row6 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf]
def row7 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) .leaf),.empty,(.branch (.branch .empty .leaf) .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]
def row8 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,(.branch .empty .leaf),(.branch .leaf .leaf)]
def row9 : Array BB6.Agent1NGram.Trie := #[]
def row10 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf]
def row11 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) .leaf),.empty,(.branch (.branch .empty .leaf) .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨graph0,graph1,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent32FastBiDFA.never table cert checked m hm)
end M263
namespace M264
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 22, 13, 13, 17, 6, 21, 24, 18, 2]
def graph0 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,9,2,3,8,4,7,5,6,0,0,0,0,0,0,9,2,0,0],#[[(false,0)],[(true,0)],[(true,1),(true,8)],[(false,2)],[(false,3)],[(false,4)],[(true,4)],[(true,3)],[(true,2)],[(false,1),(false,8)]]⟩
def graph1 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,0,3,0,2],#[[(false,0)],[(true,0)],[(true,1),(true,3)],[(true,2)]]⟩
def row0 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),.empty,(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row1 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .empty .leaf) .empty),.empty,.empty,.empty,.empty,.empty,.empty,(.branch (.branch .empty .leaf) .empty)]
def row2 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) .empty),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.empty,.empty,.empty,.empty,(.branch .empty (.branch .leaf .leaf))]
def row3 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.empty,.empty,.empty,.empty,.leaf,(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty)]
def row4 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf]
def row5 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),.empty,.empty,.empty,.empty,.empty,(.branch .empty (.branch .leaf .leaf))]
def row6 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf]
def row7 : Array BB6.Agent1NGram.Trie := #[(.branch .empty (.branch .empty .leaf)),.empty,(.branch .empty (.branch .empty .leaf)),(.branch .empty (.branch .leaf .leaf)),.empty,.empty,.empty,.empty,.empty,(.branch (.branch .leaf .leaf) .empty)]
def row8 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.empty,(.branch .leaf .leaf)]
def row9 : Array BB6.Agent1NGram.Trie := #[]
def row10 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.empty,.empty,.leaf]
def row11 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.empty,(.branch .empty (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),.leaf]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨graph0,graph1,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent32FastBiDFA.never table cert checked m hm)
end M264
namespace M308
def table : PartialMachine := FAR.fromCodes [7, 14, 11, 23, 13, 24, 17, 16, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,255,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty)) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty)) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch .leaf (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M308
namespace M4
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 0, 13, 24, 17, 3, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨4,418694030625361989,17180197173,#[(.branch (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty)) .empty) .empty) (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty)) .empty) .empty)) .empty) (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty)) .empty) .empty)),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty)) (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) .empty) .empty)) .empty) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch (.branch .empty (.branch .empty .leaf)) .empty))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch (.branch .empty (.branch .empty .leaf)) .empty))) .empty) .empty) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf .leaf)))) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) .empty)) (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty)) .empty) .empty) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) (.branch .empty (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty))))) .empty) .empty) .empty)),.empty,(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) .empty) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) .empty)) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch (.branch .empty .leaf) .empty)))) .empty)) .empty) .empty)),(.branch .empty (.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch (.branch .empty (.branch .empty .leaf)) .empty))) (.branch .empty (.branch .leaf (.branch (.branch .empty (.branch .empty .leaf)) .empty)))) .empty) .empty) .empty)),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .leaf .leaf))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) .empty) .empty)) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M4
namespace M35
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 2, 13, 24, 17, 13, 21, 15, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M35
namespace M34
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 2, 13, 9, 17, 24, 21, 11, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M34
namespace M49
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 6, 13, 3, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M49
namespace M109
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 6, 13, 23, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M109
namespace M289
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 22, 13, 9, 17, 24, 21, 0, 18, 2]
def graph0 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,3,6,4,5,4,5,0,0,0,0],#[[(false,0)],[(true,0)],[(true,1)],[(false,2)],[(false,3),(false,4)],[(true,3),(true,4)],[(true,2)]]⟩
def graph1 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,3,2,0,0],#[[(false,0)],[(true,0)],[(true,1),(true,2)],[(false,2)]]⟩
def row0 : Array BB6.Agent1NGram.Trie := #[(.branch .leaf (.branch .empty .leaf)),.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) .leaf),(.branch (.branch .empty .leaf) .leaf)]
def row1 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .empty .leaf) .empty)]
def row2 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .leaf .leaf) .empty)]
def row3 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.empty,.empty,(.branch (.branch .leaf .leaf) .leaf),(.branch (.branch .empty .leaf) .leaf)]
def row4 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf,.empty,.leaf]
def row5 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,(.branch (.branch .empty .leaf) .leaf),(.branch (.branch .leaf .leaf) .leaf),(.branch (.branch .leaf .leaf) .leaf)]
def row6 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf,.leaf]
def row7 : Array BB6.Agent1NGram.Trie := #[]
def row8 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,(.branch .empty .leaf),(.branch .leaf .leaf)]
def row9 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) .empty)]
def row10 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.empty,.leaf]
def row11 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) .leaf),(.branch (.branch .leaf .leaf) .leaf)]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨graph0,graph1,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent32FastBiDFA.never table cert checked m hm)
end M289
namespace M314
def table : PartialMachine := FAR.fromCodes [7, 18, 11, 23, 13, 17, 17, 24, 21, 6, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M314
namespace M43
def table : PartialMachine := FAR.fromCodes [7, 22, 11, 6, 13, 1, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M43
namespace M337
def table : PartialMachine := FAR.fromCodes [7, 7, 11, 23, 13, 24, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M337
namespace M322
def table : PartialMachine := FAR.fromCodes [7, 7, 11, 23, 13, 24, 17, 12, 21, 12, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,255,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch .leaf .leaf) (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .leaf (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M322
namespace M331
def table : PartialMachine := FAR.fromCodes [7, 7, 11, 23, 13, 24, 17, 12, 21, 14, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,255,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch .leaf .leaf) (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .leaf (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M331
namespace M306
def table : PartialMachine := FAR.fromCodes [7, 7, 11, 23, 13, 24, 17, 16, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) (.branch (.branch .empty .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M306
end BB6.Agent20Raw132RFLELA
