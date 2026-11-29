import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace M241
def table : PartialMachine := FAR.fromCodes [7, 9, 11, 22, 13, 19, 17, 24, 21, 17, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .leaf .leaf),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M241
namespace M344
def table : PartialMachine := FAR.fromCodes [7, 9, 11, 23, 13, 16, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),.empty,(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M344
namespace M342
def table : PartialMachine := FAR.fromCodes [7, 9, 11, 23, 13, 2, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .leaf .leaf),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M342
namespace M343
def table : PartialMachine := FAR.fromCodes [7, 9, 11, 23, 13, 14, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M343
namespace M319
def table : PartialMachine := FAR.fromCodes [7, 9, 11, 23, 13, 18, 17, 24, 21, 10, 18, 2]
def graph0 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,7,2,3,1,4,5,3,5,7,6,3,5,0,0],#[[(false,0)],[(true,0),(true,2)],[(true,1)],[(false,2),(false,4),(false,6)],[(false,3)],[(true,3),(true,4),(true,6)],[(true,5)],[(false,1),(false,5)]]⟩
def graph1 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,0,1],#[[(false,0)],[(true,0),(true,2)],[(true,1)]]⟩
def row0 : Array BB6.Agent1NGram.Trie := #[(.branch .leaf .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf),(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row1 : Array BB6.Agent1NGram.Trie := #[(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf),(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row2 : Array BB6.Agent1NGram.Trie := #[.empty,.leaf]
def row3 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf),.empty,.empty,(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf)]
def row4 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf]
def row5 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .leaf .leaf) .empty),.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),.empty,(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row6 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf]
def row7 : Array BB6.Agent1NGram.Trie := #[]
def row8 : Array BB6.Agent1NGram.Trie := #[(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf),(.branch .leaf .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row9 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch .empty .leaf),.empty,.empty,.empty,(.branch .empty .leaf)]
def row10 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf,.leaf,.empty,.empty,.leaf]
def row11 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf)]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨graph0,graph1,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent32FastBiDFA.never table cert checked m hm)
end M319
namespace M345
def table : PartialMachine := FAR.fromCodes [7, 9, 11, 23, 13, 18, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .leaf .leaf),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M345
namespace M37
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 6, 13, 0, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.empty,(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .leaf (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M37
namespace M262
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 22, 13, 24, 17, 19, 21, 17, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M262
namespace M259
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 22, 13, 9, 17, 0, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch (.branch .leaf (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch .empty (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),.empty,.leaf,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M259
namespace M260
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 22, 13, 9, 17, 6, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M260
namespace M261
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 22, 13, 9, 17, 11, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M261
namespace M307
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 16, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) (.branch (.branch .empty .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M307
namespace M355
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 16, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M355
namespace M364
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 1, 21, 20, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨2,65535,64597,#[(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) .empty)))),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty) .empty),.empty,(.branch (.branch (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty))) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)))),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty)),(.branch .empty (.branch (.branch (.branch .empty (.branch (.branch .leaf .leaf) .empty)) .empty) (.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))))),(.branch (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .empty (.branch .leaf .leaf)))))),(.branch (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))) (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M364
namespace M304
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 2, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M304
namespace M353
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 2, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M353
namespace M354
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 14, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M354
namespace M311
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 18, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) (.branch (.branch .empty .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M311
namespace M334
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 18, 21, 14, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M334
namespace M356
def table : PartialMachine := FAR.fromCodes [7, 13, 11, 23, 13, 24, 17, 18, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M356
namespace M117
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 8, 13, 23, 17, 24, 21, 6, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,229,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch .empty (.branch (.branch .leaf .leaf) .empty))),.empty,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch .empty (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M117
namespace M47
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 6, 13, 2, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M47
namespace M107
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 6, 13, 23, 17, 24, 21, 6, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M107
namespace M108
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 6, 13, 23, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M108
namespace M184
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 18, 13, 23, 17, 24, 21, 6, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M184
end BB6.Agent20Raw132RFLELA
