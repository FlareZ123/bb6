import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace M285
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 22, 13, 24, 17, 13, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.leaf,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M285
namespace M288
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 22, 13, 24, 17, 13, 21, 15, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M288
namespace M284
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 22, 13, 9, 17, 24, 21, 0, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch (.branch .leaf (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),.empty,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.leaf,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M284
namespace M286
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 22, 13, 9, 17, 24, 21, 6, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M286
namespace M287
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 22, 13, 9, 17, 24, 21, 11, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M287
namespace M362
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 23, 13, 24, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M362
namespace M315
def table : PartialMachine := FAR.fromCodes [7, 17, 11, 23, 13, 2, 17, 24, 21, 8, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨2,65535,65365,#[(.branch .leaf (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) .empty)))),(.branch .empty (.branch (.branch (.branch .empty (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))) (.branch (.branch .empty (.branch (.branch .leaf .leaf) .empty)) (.branch .empty (.branch (.branch .leaf .leaf) .empty))))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty)))) .empty),(.branch (.branch .empty (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty))) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) .empty) (.branch (.branch (.branch .leaf .leaf) .leaf) .empty)))),.empty,(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) .empty)))),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty))) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) .empty)) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))))),(.branch (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) .empty) (.branch (.branch .empty (.branch .empty (.branch .leaf .leaf))) (.branch .empty (.branch .empty (.branch .leaf .leaf)))))),(.branch (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) .empty) (.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf)))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M315
namespace M363
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M363
namespace M323
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 12, 21, 12, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,255,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch .leaf .leaf) (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .leaf (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M323
namespace M332
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 12, 21, 14, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,255,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch .leaf .leaf) (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .leaf (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M332
namespace M309
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 16, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) (.branch (.branch .empty .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M309
namespace M305
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 2, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) (.branch (.branch .empty .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M305
namespace M325
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 14, 21, 12, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,255,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),.empty,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M325
namespace M312
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 18, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) (.branch (.branch .empty .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M312
namespace M335
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 18, 21, 14, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M335
namespace M330
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 22, 21, 13, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M330
namespace M328
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 24, 17, 23, 21, 12, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M328
namespace M320
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 18, 17, 24, 21, 10, 18, 2]
def graph0 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,7,2,3,1,4,5,3,5,7,6,3,5,0,0],#[[(false,0)],[(true,0),(true,2)],[(true,1)],[(false,2),(false,4),(false,6)],[(false,3)],[(true,3),(true,4),(true,6)],[(true,5)],[(false,1),(false,5)]]⟩
def graph1 : BB6.Agent32FastBiDFA.Graph := ⟨#[0,1,0,2,0,1],#[[(false,0)],[(true,0),(true,2)],[(true,1)]]⟩
def row0 : Array BB6.Agent1NGram.Trie := #[(.branch .leaf .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf),(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row1 : Array BB6.Agent1NGram.Trie := #[(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf),(.branch .empty .leaf),(.branch (.branch .empty .leaf) .empty),(.branch .empty .leaf)]
def row2 : Array BB6.Agent1NGram.Trie := #[.empty,.leaf]
def row3 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf),.empty,.empty,(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf)]
def row4 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf]
def row5 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .empty .leaf) .empty),.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) .empty),.empty,(.branch (.branch .empty .leaf) .empty)]
def row6 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.empty,.leaf]
def row7 : Array BB6.Agent1NGram.Trie := #[]
def row8 : Array BB6.Agent1NGram.Trie := #[(.branch .empty .leaf),.empty,(.branch .empty .leaf),(.branch .empty .leaf),(.branch .leaf .leaf),.empty,(.branch .empty .leaf)]
def row9 : Array BB6.Agent1NGram.Trie := #[.empty,(.branch .empty .leaf),.empty,.empty,.empty,(.branch .empty .leaf)]
def row10 : Array BB6.Agent1NGram.Trie := #[.empty,.empty,.leaf,.leaf,.empty,.empty,.leaf]
def row11 : Array BB6.Agent1NGram.Trie := #[(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .empty .leaf),(.branch .empty .leaf)]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨graph0,graph1,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent32FastBiDFA.never table cert checked m hm)
end M320
namespace M317
def table : PartialMachine := FAR.fromCodes [7, 21, 11, 23, 13, 22, 17, 24, 21, 9, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .leaf .leaf),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M317
namespace M0
def table : PartialMachine := FAR.fromCodes [7, 6, 11, 0, 13, 10, 17, 15, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,197,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),.empty,.leaf,.leaf]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M0
namespace M11
def table : PartialMachine := FAR.fromCodes [7, 6, 11, 2, 13, 17, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M11
namespace M10
def table : PartialMachine := FAR.fromCodes [7, 6, 11, 2, 13, 10, 17, 15, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M10
namespace M12
def table : PartialMachine := FAR.fromCodes [7, 6, 11, 2, 13, 18, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M12
namespace M13
def table : PartialMachine := FAR.fromCodes [7, 6, 11, 2, 13, 19, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M13
namespace M146
def table : PartialMachine := FAR.fromCodes [7, 6, 11, 10, 13, 23, 17, 15, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,197,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),.empty,.leaf,(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M146
end BB6.Agent20Raw132RFLELA
