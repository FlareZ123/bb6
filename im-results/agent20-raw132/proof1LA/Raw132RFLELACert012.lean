import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace M250
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 13, 17, 9, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M250
namespace M251
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 13, 17, 13, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M251
namespace M253
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 17, 17, 24, 21, 8, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.empty,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.leaf,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M253
namespace M254
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 17, 17, 24, 21, 9, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M254
namespace M255
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 17, 17, 24, 21, 17, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M255
namespace M248
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 10, 17, 4, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),.empty,.leaf,(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M248
namespace M249
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 10, 17, 15, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M249
namespace M252
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 15, 17, 13, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M252
namespace M256
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 22, 13, 19, 17, 24, 21, 17, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M256
namespace M347
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 23, 13, 17, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M347
namespace M348
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 23, 13, 21, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M348
namespace M346
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 23, 13, 7, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M346
namespace M349
def table : PartialMachine := FAR.fromCodes [7, 11, 11, 23, 13, 23, 17, 24, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M349
namespace M201
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 20, 13, 24, 17, 14, 21, 4, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),.leaf,(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M201
namespace M202
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 20, 13, 24, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,197,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty)),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M202
namespace M26
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 2, 13, 24, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M26
namespace M27
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 2, 13, 24, 17, 23, 21, 12, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) (.branch .empty .leaf))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .leaf (.branch .empty .leaf)) (.branch .leaf (.branch .empty .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M27
namespace M28
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 2, 13, 24, 17, 23, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M28
namespace M38
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 6, 13, 0, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),.empty,(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M38
namespace M145
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 10, 13, 20, 17, 11, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨3,100620869,1051669,#[(.branch .leaf (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) .leaf)) .empty)) .empty)),(.branch .empty (.branch (.branch .empty .leaf) .empty)),(.branch (.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch (.branch .empty .leaf) .empty) .empty)) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch (.branch .empty .leaf) .leaf))) (.branch .empty (.branch .empty (.branch (.branch .empty .leaf) .leaf)))) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) .leaf)) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) .leaf)) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) .leaf)) .empty)) .empty)),(.branch .empty (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) .leaf)) .empty)) .empty)),(.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .leaf) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .leaf)) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) .leaf)) .empty)) .empty)),.empty,(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty) .empty) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .leaf)) .empty)) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M145
namespace M119
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 10, 13, 2, 17, 13, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch .empty (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M119
namespace M175
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 14, 13, 24, 17, 23, 21, 12, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) (.branch .empty .leaf))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .empty .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) .empty))),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch (.branch .leaf (.branch .leaf .leaf)) (.branch .leaf (.branch .leaf .leaf))))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M175
namespace M176
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 14, 13, 24, 17, 23, 21, 18, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M176
namespace M181
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 18, 13, 24, 17, 13, 21, 2, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) .empty),.empty,.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M181
namespace M186
def table : PartialMachine := FAR.fromCodes [7, 15, 11, 18, 13, 24, 17, 11, 21, 20, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,29,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) .empty)),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .empty .leaf) (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty),(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch .empty (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch .leaf (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M186
end BB6.Agent20Raw132RFLELA
