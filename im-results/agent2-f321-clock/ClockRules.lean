import ClockChecker
namespace BB6.Agent2F321Clock
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def hub (p : Nat) (a b c d : Lin) : SCfg :=
  ⟨2,true,[one [true],⟨[true,false],a⟩,⟨[true],b⟩],
    [⟨[false,true],c⟩] ++
    (if p=3 then [] else [one [true]]) ++
    (if p=1 ∨ p=4 then [⟨[false,true],d⟩] else []) ++
    (if p=1 then [one [true]] else [])⟩

def P (p a b c d : Nat) : Cfg := (hub p (lc a) (lc b) (lc c) (lc d)).den ⟨0,0,0,0⟩

theorem hub_den (p : Nat) (a b c d : Lin) (v : Env) :
    (hub p a b c d).den v = P p (a.eval v) (b.eval v) (c.eval v) (d.eval v) := by
  simp [hub,SCfg.den,P]; split <;> split <;> split <;> simp

def halt6 (b c : Lin) : SCfg :=
  ⟨0,false,[one [true],⟨[true],b⟩],
   [one [false],one [true],one [true],one [true],one [false],
      ⟨[true,false],c.add (lc 1)⟩,one [true],one [true]]⟩

def haltCfg (b c : Nat) : Cfg := (halt6 (lc b) (lc c)).den ⟨0,0,0,0⟩

theorem halt_den (b c : Lin) (v : Env) :
    (halt6 b c).den v = haltCfg (b.eval v) (c.eval v) := by
  simp [halt6,haltCfg,SCfg.den]

theorem halt6_none (b c : Nat) : step true (haltCfg b c)=none := rfl

-- Compact certificate opcodes: 0=step, 1=shift, 1000*op+100*left+10*pos+arg.
-- 11000..11003 are the four literal substitutions of .app 1.
def decode (n : Nat) : Ins :=
  match n with
  | 0 => .step
  | 1 => .shift
  | 11000 => .app (lc 0) ⟨1,0,1,0,0⟩
  | 11001 => .app ⟨1,0,1,0,0⟩ ⟨1,0,0,1,0⟩
  | 11002 => .app (lc 0) (lc 0)
  | 11003 => .app (lc 0) ⟨2,0,0,1,0⟩
  | n =>
    let left := n / 100 % 10 == 1
    let pos := n / 10 % 10
    let arg := n % 10
    let op := match n / 1000 with
      | 2 => RW.splitF
      | 3 => .merge
      | 4 => .unpack
      | 5 => .pack arg
      | 6 => .zdrop
      | 7 => .group arg
      | 8 => .rot arg
      | 9 => .rotB arg
      | _ => .zins (if arg=1 then [true] else if arg=2 then [true,false] else [false,true])
    .rw left pos op

def cert (xs : List Nat) := xs.map decode


def pf1 := cert [1, 0, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5102, 3100, 1, 0, 6100, 7102, 1, 0, 10111, 10112, 2020, 4020, 9031, 9021, 9011, 3000, 8001, 8011, 8021, 8031, 5022, 3020, 5002, 3000]
theorem checked1 : symRun pf1 (hub 1 ⟨0,0,0,0,0⟩ ⟨0,0,2,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ ⟨2,0,1,1,0⟩ ⟨0,0,0,0,0⟩,⟨15,0,2,6,0⟩) := by decide
theorem rule1 (a b c d : Nat) : Run true (15 + 2*b + 6*c) (P 1 (0) (2*b) (c) (0)) (P 2 (0) (0) (2 + b + c) (0)) := by
  have h := symRun_sound checked1 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf6 := cert [1, 0, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5102, 3100, 1, 0, 2100, 4100, 0, 0, 6100, 2100, 0, 2100, 0, 2100]
theorem checked6 : symRun pf6 (hub 1 ⟨1,0,0,0,0⟩ ⟨3,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (halt6 ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩,⟨18,0,0,6,0⟩) := by decide
theorem rule6 (a b c d : Nat) : Run true (18 + 6*c) (P 1 (1) (3 + b) (c) (0)) (haltCfg b c) := by
  have h := symRun_sound checked6 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [halt_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf7 := cert [1, 0, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5102, 3100, 1, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 0, 2040, 4040, 9051, 9041, 9031, 9021, 8021, 8031, 8041, 8051, 8061, 5052, 3050, 5032, 3030, 5002]
theorem checked7 : symRun pf7 (hub 1 ⟨2,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 1 ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨1,0,0,0,0⟩ ⟨2,0,0,1,0⟩,⟨20,0,0,6,0⟩) := by decide
theorem rule7 (a b c d : Nat) : Run true (20 + 6*c) (P 1 (2 + a) (b) (c) (0)) (P 1 (a) (b) (1) (2 + c)) := by
  have h := symRun_sound checked7 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf10 := cert [1, 0, 2000, 4000, 0, 0, 0, 9101, 1, 0, 0, 6100, 7102, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8001, 0, 0, 9001, 10113, 11000, 6000, 5002, 3000, 11001, 6000, 0, 0, 5002, 3000, 1, 0, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 9111, 3140, 3130, 3120, 2040, 4040, 9051, 9041, 9031, 9021, 8021, 8031, 8041, 8051, 8061, 5052, 3050, 5032, 3030, 5002]
theorem checked10 : symRun pf10 (hub 1 ⟨0,0,0,0,0⟩ ⟨2,0,2,0,0⟩ ⟨0,0,0,1,0⟩ ⟨1,0,0,0,1⟩) = some (hub 4 ⟨0,0,1,1,0⟩ ⟨4,0,0,0,0⟩ ⟨1,0,0,0,0⟩ ⟨2,0,0,0,1⟩,⟨48,0,6,10,6⟩) := by decide
theorem rule10 (a b c d : Nat) : Run true (48 + 6*b + 10*c + 6*d) (P 1 (0) (2 + 2*b) (c) (1 + d)) (P 4 (b + c) (4) (1) (2 + d)) := by
  have h := symRun_sound checked10 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf12 := cert [1, 0, 2000, 4000, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 9021, 9011, 9001, 9051, 8051, 8001, 8011, 8021, 8031, 5022, 3020, 5002, 3000]
theorem checked12 : symRun pf12 (hub 1 ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨1,0,0,0,1⟩) = some (hub 1 ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨2,0,0,1,0⟩ ⟨0,0,0,0,1⟩,⟨8,0,0,6,0⟩) := by decide
theorem rule12 (a b c d : Nat) : Run true (8 + 6*c) (P 1 (1 + a) (b) (c) (1 + d)) (P 1 (a) (b) (2 + c) (d)) := by
  have h := symRun_sound checked12 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf14 := cert [1, 0, 0, 0, 0, 9101, 1, 0, 0, 6100, 7102, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8001, 0, 0, 9001, 10113, 11002, 6000, 5002, 3000, 11003, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 9111, 3140, 3130, 3120, 5032, 5002]
theorem checked14 : symRun pf14 (hub 2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ ⟨1,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 1 ⟨0,0,0,1,0⟩ ⟨4,0,0,0,0⟩ ⟨1,0,0,0,0⟩ ⟨1,0,0,0,0⟩,⟨48,0,0,10,0⟩) := by decide
theorem rule14 (a b c d : Nat) : Run true (48 + 10*c) (P 2 (0) (0) (1 + c) (0)) (P 1 (c) (4) (1) (1)) := by
  have h := symRun_sound checked14 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf15 := cert [1, 0, 0, 0, 0, 9101, 1, 0, 0, 6100, 7102, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8001, 0, 0, 9001, 10113, 11000, 6000, 5002, 3000, 11001, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 9111, 3140, 3130, 3120, 5032, 5002]
theorem checked15 : symRun pf15 (hub 2 ⟨0,0,0,0,0⟩ ⟨2,0,2,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 1 ⟨0,0,1,1,0⟩ ⟨4,0,0,0,0⟩ ⟨1,0,0,0,0⟩ ⟨1,0,0,0,0⟩,⟨44,0,6,10,0⟩) := by decide
theorem rule15 (a b c d : Nat) : Run true (44 + 6*b + 10*c) (P 2 (0) (2 + 2*b) (c) (0)) (P 1 (b + c) (4) (1) (1)) := by
  have h := symRun_sound checked15 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf17 := cert [1, 0, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 9021, 9011, 9001, 8001, 8011, 8021, 8031, 5022, 3020, 5002, 3000]
theorem checked17 : symRun pf17 (hub 2 ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 3 ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨2,0,0,1,0⟩ ⟨0,0,0,0,0⟩,⟨8,0,0,6,0⟩) := by decide
theorem rule17 (a b c d : Nat) : Run true (8 + 6*c) (P 2 (1 + a) (b) (c) (0)) (P 3 (a) (b) (2 + c) (0)) := by
  have h := symRun_sound checked17 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf20 := cert [1, 0, 0, 0, 0, 0, 0, 9101, 1, 0, 0, 6100, 7102, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8001, 0, 0, 9001, 10113, 11000, 6000, 5002, 3000, 11001, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 9111, 3140, 3130, 3120, 5052, 5032, 3030, 5002]
theorem checked20 : symRun pf20 (hub 3 ⟨0,0,0,0,0⟩ ⟨2,0,2,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 1 ⟨0,0,1,1,0⟩ ⟨4,0,0,0,0⟩ ⟨1,0,0,0,0⟩ ⟨2,0,0,0,0⟩,⟨52,0,6,10,0⟩) := by decide
theorem rule20 (a b c d : Nat) : Run true (52 + 6*b + 10*c) (P 3 (0) (2 + 2*b) (c) (0)) (P 1 (b + c) (4) (1) (2)) := by
  have h := symRun_sound checked20 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf22 := cert [1, 0, 0, 0, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 9021, 9011, 9001, 8001, 8011, 8021, 8031, 5022, 3020, 5002, 3000]
theorem checked22 : symRun pf22 (hub 3 ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 2 ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨2,0,0,1,0⟩ ⟨0,0,0,0,0⟩,⟨10,0,0,6,0⟩) := by decide
theorem rule22 (a b c d : Nat) : Run true (10 + 6*c) (P 3 (1 + a) (b) (c) (0)) (P 2 (a) (b) (2 + c) (0)) := by
  have h := symRun_sound checked22 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf25 := cert [1, 0, 6000, 0, 0, 0, 9101, 1, 0, 0, 6100, 7102, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8001, 0, 0, 9001, 10113, 11000, 6000, 5002, 3000, 11001, 6000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 9111, 3140, 3130, 3120, 5032, 5002]
theorem checked25 : symRun pf25 (hub 4 ⟨0,0,0,0,0⟩ ⟨2,0,2,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 1 ⟨0,0,1,1,0⟩ ⟨4,0,0,0,0⟩ ⟨1,0,0,0,0⟩ ⟨1,0,0,0,0⟩,⟨44,0,6,10,0⟩) := by decide
theorem rule25 (a b c d : Nat) : Run true (44 + 6*b + 10*c) (P 4 (0) (2 + 2*b) (c) (0)) (P 1 (b + c) (4) (1) (1)) := by
  have h := symRun_sound checked25 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf27 := cert [1, 0, 6000, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 9021, 9011, 9001, 8001, 8011, 8021, 8031, 5022, 3020, 5002, 3000]
theorem checked27 : symRun pf27 (hub 4 ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,0⟩) = some (hub 3 ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨2,0,0,1,0⟩ ⟨0,0,0,0,0⟩,⟨8,0,0,6,0⟩) := by decide
theorem rule27 (a b c d : Nat) : Run true (8 + 6*c) (P 4 (1 + a) (b) (c) (0)) (P 3 (a) (b) (2 + c) (0)) := by
  have h := symRun_sound checked27 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf30 := cert [1, 0, 2000, 4000, 0, 0, 0, 9101, 1, 0, 0, 6100, 7102, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8001, 0, 0, 9001, 10113, 11000, 6000, 5002, 3000, 11001, 6000, 0, 0, 5002, 3000, 1, 0, 0, 0, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 2100, 4100, 0, 0, 0, 9111, 3140, 3130, 3120, 2040, 4040, 9051, 9041, 9031, 9021, 8021, 8031, 8041, 8051, 8061, 5052, 3050, 5032, 3030, 5002]
theorem checked30 : symRun pf30 (hub 4 ⟨0,0,0,0,0⟩ ⟨2,0,2,0,0⟩ ⟨0,0,0,1,0⟩ ⟨1,0,0,0,1⟩) = some (hub 1 ⟨0,0,1,1,0⟩ ⟨4,0,0,0,0⟩ ⟨1,0,0,0,0⟩ ⟨2,0,0,0,1⟩,⟨50,0,6,10,6⟩) := by decide
theorem rule30 (a b c d : Nat) : Run true (50 + 6*b + 10*c + 6*d) (P 4 (0) (2 + 2*b) (c) (1 + d)) (P 1 (b + c) (4) (1) (2 + d)) := by
  have h := symRun_sound checked30 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def pf32 := cert [1, 0, 2000, 4000, 0, 0, 0, 9101, 1, 0, 0, 2100, 4100, 0, 0, 9021, 9011, 9001, 9051, 8051, 8001, 8011, 8021, 8031, 5022, 3020, 5002, 3000]
theorem checked32 : symRun pf32 (hub 4 ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨1,0,0,0,1⟩) = some (hub 4 ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨2,0,0,1,0⟩ ⟨0,0,0,0,1⟩,⟨8,0,0,6,0⟩) := by decide
theorem rule32 (a b c d : Nat) : Run true (8 + 6*c) (P 4 (1 + a) (b) (c) (1 + d)) (P 4 (a) (b) (2 + c) (d)) := by
  have h := symRun_sound checked32 ⟨a,b,c,d⟩
  rw [hub_den] at h
  rw [hub_den] at h
  simpa [Lin.eval,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


def initCert := cert [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10111, 10112, 5022, 5002, 3000]
theorem initChecked : symRun initCert ⟨0,true,[],[]⟩ = some
    (hub 2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ ⟨2,0,0,0,0⟩ ⟨0,0,0,0,0⟩,lc 12) := by decide
theorem initRule : Run true 12 ⟨0,true,[],[]⟩ (P 2 0 0 2 0) := by
  have h := symRun_sound initChecked ⟨0,0,0,0⟩
  rw [hub_den] at h
  exact h
#print axioms initRule
#print axioms rule6
#print axioms rule30
end BB6.Agent2F321Clock
