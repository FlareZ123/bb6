import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace M112
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 8, 13, 6, 17, 24, 21, 15, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨2,24575,1077,#[(.branch .leaf (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) .empty) .empty)),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .empty)),(.branch (.branch (.branch (.branch .empty (.branch (.branch .leaf .leaf) .empty)) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .empty)),(.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf)) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch (.branch .leaf .leaf) .empty)) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty)) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)),.empty,(.branch (.branch (.branch (.branch (.branch (.branch .empty .leaf) .leaf) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) .empty) .empty)),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) .empty) .empty) (.branch (.branch (.branch (.branch .leaf .leaf) .leaf) .empty) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M112
namespace M111
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 8, 13, 6, 17, 15, 21, 10, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M111
namespace M113
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 8, 13, 10, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M113
namespace M114
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 8, 13, 10, 17, 19, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M114
namespace M115
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 8, 13, 14, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M115
namespace M148
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 12, 13, 24, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,255,197,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),.empty,(.branch (.branch (.branch .empty .leaf) .empty) .empty),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) .empty),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),.empty,(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .leaf (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty)),(.branch (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M148
namespace M177
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 16, 13, 10, 17, 15, 21, 6, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .leaf),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M177
namespace M59
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 12, 17, 4, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M59
namespace M60
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 12, 17, 13, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M60
namespace M61
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 12, 17, 15, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M61
namespace M62
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 12, 17, 23, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨1,239,245,#[(.branch .leaf (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty)),.empty,(.branch (.branch (.branch .empty .leaf) .empty) (.branch .empty (.branch (.branch .leaf .leaf) (.branch .empty .leaf)))),(.branch (.branch (.branch .empty (.branch .leaf .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty),(.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty),(.branch (.branch .empty (.branch (.branch .leaf .leaf) (.branch .leaf .leaf))) .empty),(.branch (.branch (.branch .leaf (.branch .empty .leaf)) .empty) (.branch (.branch (.branch .leaf .leaf) (.branch .empty .leaf)) .empty)),(.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) (.branch (.branch .empty (.branch .leaf .leaf)) (.branch .empty (.branch .leaf .leaf)))),(.branch (.branch (.branch (.branch .leaf .leaf) .empty) .empty) .empty)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M62
namespace M79
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 16, 17, 15, 21, 10, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .leaf),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M79
namespace M63
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 13, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M63
namespace M65
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 13, 17, 22, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M65
namespace M64
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 13, 17, 19, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M64
namespace M80
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 17, 17, 24, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M80
namespace M53
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 10, 17, 8, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M53
namespace M56
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 10, 17, 17, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M56
namespace M54
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 10, 17, 14, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M54
namespace M55
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 10, 17, 15, 21, 24, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),.empty,.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M55
namespace M57
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 10, 17, 19, 21, 15, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M57
namespace M58
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 10, 17, 19, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M58
namespace M66
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 14, 17, 8, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,15,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M66
namespace M67
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 14, 17, 9, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M67
namespace M69
def table : PartialMachine := FAR.fromCodes [7, 24, 11, 6, 13, 14, 17, 17, 21, 19, 18, 2]
def cert : BB6.Agent1NGram.Cert := ⟨0,15,13,#[(.branch .leaf (.branch .leaf .leaf)),.empty,(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),.leaf,(.branch .empty (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch .leaf .leaf)]⟩
theorem checked : BB6.Agent1NGram.check table cert = true := by decide
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent1NGram.never table cert checked m hm)
end M69
end BB6.Agent20Raw132RFLELA
