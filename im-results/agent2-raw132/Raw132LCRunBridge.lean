import Raw132LCRunCert
import Raw132LDRunBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LCRunBridge
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent2Raw132LDRunKernel (Block Stacks)
open BB6.Agent2Raw132LCRunKernel
open BB6.Agent2Raw132LCRunCert
open BB6.Agent2Raw132LDRunBridge (Equiv equiv_run equiv_symm equiv_trans leftWord rightWord)

def table (v : Bool) : PartialMachine :=
  if v then FAR.fromCodes [7,0,11,3,13,7,17,21,10,24,22,0]
  else FAR.fromCodes [7,0,11,3,13,4,17,21,10,24,22,0]

def cfg (s : Stacks) : Z0 := ⟨0, false :: leftWord s.1, rightWord s.2⟩

def Realizes (v : Bool) (l : List Nat) (r : List Block) : Prop :=
  ∀ p, macroPlan (plan v) l r = some p → ∃ z,
    0 < p.steps ∧ run0 (table v) p.steps (cfg (l,r)) = some z ∧ Equiv z (cfg (execute p l r))

theorem local0_000 : Realizes false [] [] := by
  intro p hp
  change some (⟨[],[(2,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_001 : Realizes false [] [(2,4)] := by
  intro p hp
  change some (⟨[0,2],[(1,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_002 (lt : List Nat) : Realizes false (0::lt) [(1,2)] := by
  intro p hp
  change some (⟨[2],[(0,1)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_003 (lt : List Nat) : Realizes false (2::lt) [(0,1)] := by
  intro p hp
  change some (⟨[4],[],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_004 (lt : List Nat) : Realizes false (4::lt) [] := by
  intro p hp
  change some (⟨[],[(6,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_005 (lt : List Nat) : Realizes false (2::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(4,4),(1,4)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_006 (rt : List Block) : Realizes false [] ((4,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,0,2],[(1,3),(1,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_007 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,3)::(1,4)::rt) := by
  intro p hp
  change some (⟨[2],[(0,2),(1,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_008 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,2)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(6,4)],7⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_009 (lt : List Nat) : Realizes false (0::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(2,4),(1,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_010 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,4],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_011 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,2)::(1,4)::rt) := by
  intro p hp
  change some (⟨[2],[(0,1),(1,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_012 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,1)::(1,4)::rt) := by
  intro p hp
  change some (⟨[4],[(0,4)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_013 (lt : List Nat) : Realizes false (4::lt) [(0,4)] := by
  intro p hp
  change some (⟨[],[(7,2)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_014 (lt : List Nat) : Realizes false (4::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(6,4),(2,2)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_015 (rt : List Block) : Realizes false [] ((6,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(1,4),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_016 (rt : List Block) : Realizes false [] ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,2],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_017 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((0,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(7,2),(2,2)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_018 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((7,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(4,4),(2,2),(2,2)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_019 (rt : List Block) : Realizes false [] ((4,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,0,2],[(1,3),(2,2)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_020 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,3)::(2,2)::rt) := by
  intro p hp
  change some (⟨[2],[(0,2),(2,2)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_021 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(7,2)],7⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_022 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((7,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(2,2),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_023 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((2,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,4],[(1,2),(2,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_024 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[2],[(0,1),(2,2)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_025 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,1)::(2,2)::rt) := by
  intro p hp
  change some (⟨[4],[(1,2)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_026 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((1,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[6],[(0,1),(2,2)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_027 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((0,1)::(2,2)::rt) := by
  intro p hp
  change some (⟨[8],[(1,2)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_028 (lt : List Nat) : Realizes false (8::lt) [(1,2)] := by
  intro p hp
  change some (⟨[10],[(0,1)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_029 (lt : List Nat) : Realizes false (10::lt) [(0,1)] := by
  intro p hp
  change some (⟨[12],[],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_030 (lt : List Nat) : Realizes false (12::lt) [] := by
  intro p hp
  change some (⟨[],[(14,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_031 (lt : List Nat) : Realizes false (4::lt) [(14,4)] := by
  intro p hp
  change some (⟨[],[(6,4),(9,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_032 (rt : List Block) : Realizes false [] ((6,4)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(1,4),(9,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_033 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((0,4)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(7,2),(9,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_034 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((7,2)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(4,4),(2,2),(9,4)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_035 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((7,2)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(2,2),(9,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_036 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((1,2)::(9,4)::rt) := by
  intro p hp
  change some (⟨[6],[(0,1),(9,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_037 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((0,1)::(9,4)::rt) := by
  intro p hp
  change some (⟨[8],[(8,4)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_038 (lt : List Nat) : Realizes false (8::lt) [(8,4)] := by
  intro p hp
  change some (⟨[],[(10,4),(3,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_039 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((10,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(6,4),(5,4),(3,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_040 (rt : List Block) : Realizes false [] ((6,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(1,4),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_041 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((0,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(7,2),(5,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_042 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((7,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(4,4),(2,2),(5,4)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_043 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((7,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(2,2),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_044 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((1,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[6],[(0,1),(5,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_045 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((0,1)::(5,4)::rt) := by
  intro p hp
  change some (⟨[8],[(4,4)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_046 (lt : List Nat) (rt : List Block) : Realizes false (8::lt) ((4,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[0,0,10],[(1,3),(3,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_047 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,3)::(3,4)::rt) := by
  intro p hp
  change some (⟨[2],[(0,2),(3,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_048 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,2)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4)],7⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_049 (lt : List Nat) : Realizes false (0::lt) [(8,4)] := by
  intro p hp
  change some (⟨[],[(2,4),(3,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_050 (lt : List Nat) (rt : List Block) : Realizes false (10::lt) ((2,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[0,12],[(1,2),(3,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_051 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,2)::(3,4)::rt) := by
  intro p hp
  change some (⟨[2],[(0,1),(3,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_052 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,1)::(3,4)::rt) := by
  intro p hp
  change some (⟨[4],[(2,4)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_053 (lt : List Nat) : Realizes false (4::lt) [(2,4)] := by
  intro p hp
  change some (⟨[0,6],[(1,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_054 (lt : List Nat) : Realizes false (6::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(8,4),(1,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_055 (lt : List Nat) (rt : List Block) : Realizes false (12::lt) ((8,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(14,4),(3,4),(1,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_056 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((14,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(6,4),(9,4),(3,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_057 (lt : List Nat) (rt : List Block) : Realizes false (8::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(3,4),(3,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_058 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(3,4),(3,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_059 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((2,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(3,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_060 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_061 (lt : List Nat) : Realizes false (6::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(8,4),(2,2)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_062 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((8,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(3,4),(2,2)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_063 (lt : List Nat) (rt : List Block) : Realizes false (12::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(14,4),(3,4),(3,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_064 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((2,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(2,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_065 (lt : List Nat) : Realizes false (4::lt) [(1,2)] := by
  intro p hp
  change some (⟨[6],[(0,1)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_066 (lt : List Nat) : Realizes false (6::lt) [(0,1)] := by
  intro p hp
  change some (⟨[8],[],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_067 (lt : List Nat) : Realizes false (8::lt) [] := by
  intro p hp
  change some (⟨[],[(10,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_068 (lt : List Nat) : Realizes false (6::lt) [(10,4)] := by
  intro p hp
  change some (⟨[],[(8,4),(5,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_069 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(3,4),(3,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_070 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((8,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(3,4),(5,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_071 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((2,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(5,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_072 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[2],[(0,1),(5,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_073 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,1)::(5,4)::rt) := by
  intro p hp
  change some (⟨[4],[(4,4)],2⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_074 (lt : List Nat) : Realizes false (4::lt) [(4,4)] := by
  intro p hp
  change some (⟨[0,0,6],[(1,3)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_075 (lt : List Nat) : Realizes false (0::lt) [(1,3)] := by
  intro p hp
  change some (⟨[2],[(0,2)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_076 (lt : List Nat) : Realizes false (2::lt) [(0,2)] := by
  intro p hp
  change some (⟨[],[],7⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_077 (lt : List Nat) : Realizes false (0::lt) [] := by
  intro p hp
  change some (⟨[],[(2,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_078 (lt : List Nat) : Realizes false (6::lt) [(2,4)] := by
  intro p hp
  change some (⟨[0,8],[(1,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_079 (lt : List Nat) : Realizes false (8::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(10,4),(1,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_080 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((10,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(5,4),(1,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_081 (lt : List Nat) (rt : List Block) : Realizes false (12::lt) ((8,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(14,4),(3,4),(5,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_082 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((4,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,0,6],[(1,3),(1,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_083 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,8],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_084 (lt : List Nat) : Realizes false (8::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(10,4),(2,2)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_085 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((10,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(5,4),(2,2)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_086 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((4,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,0,6],[(1,3),(2,2)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_087 (lt : List Nat) : Realizes false (0::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(2,4),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_088 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((2,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,8],[(1,2),(2,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_089 (lt : List Nat) : Realizes false (8::lt) [(10,4)] := by
  intro p hp
  change some (⟨[],[(10,4),(5,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_090 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((10,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(5,4),(5,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_091 (lt : List Nat) (rt : List Block) : Realizes false (4::lt) ((4,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[0,0,6],[(1,3),(5,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_092 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((1,3)::(5,4)::rt) := by
  intro p hp
  change some (⟨[2],[(0,2),(5,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_093 (lt : List Nat) (rt : List Block) : Realizes false (2::lt) ((0,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4)],7⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_094 (lt : List Nat) : Realizes false (0::lt) [(10,4)] := by
  intro p hp
  change some (⟨[],[(2,4),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_095 (lt : List Nat) (rt : List Block) : Realizes false (6::lt) ((2,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[0,8],[(1,2),(5,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_096 (lt : List Nat) (rt : List Block) : Realizes false (8::lt) ((10,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(5,4),(1,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_097 (lt : List Nat) (rt : List Block) : Realizes false (8::lt) ((10,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(5,4),(2,2)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_098 (lt : List Nat) (rt : List Block) : Realizes false (8::lt) ((10,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(5,4),(5,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_099 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((10,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(5,4),(1,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_100 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((10,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(5,4),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local0_101 (lt : List Nat) (rt : List Block) : Realizes false (0::lt) ((10,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(5,4),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem bridge0 (l : List Nat) (r : List Block) (hs : Good cert0 (l,r)) : Realizes false l r := by
  have h : context l r ∈ contexts0 := context_mem false l r hs
  cases l with
  | nil =>
    cases r with
    | nil =>
        simp [context,contexts0] at h
        exact local0_000
    | cons a t =>
      cases t with
      | nil =>
          rcases a with ⟨r0,s0⟩
          simp [context,contexts0] at h
          rcases h with ⟨rfl,rfl⟩
          exact local0_001
      | cons b rt =>
          rcases a with ⟨r0,s0⟩
          rcases b with ⟨r1,s1⟩
          simp [context,contexts0] at h
          rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
          · exact local0_006 rt
          · exact local0_015 rt
          · exact local0_016 rt
          · exact local0_019 rt
          · exact local0_032 rt
          · exact local0_040 rt
  | cons k lt =>
    cases r with
    | nil =>
        simp [context,contexts0] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact local0_004 lt
        · exact local0_030 lt
        · exact local0_067 lt
        · exact local0_077 lt
    | cons a t =>
      cases t with
      | nil =>
          rcases a with ⟨r0,s0⟩
          simp [context,contexts0] at h
          rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
          · exact local0_002 lt
          · exact local0_003 lt
          · exact local0_005 lt
          · exact local0_009 lt
          · exact local0_013 lt
          · exact local0_014 lt
          · exact local0_028 lt
          · exact local0_029 lt
          · exact local0_031 lt
          · exact local0_038 lt
          · exact local0_049 lt
          · exact local0_053 lt
          · exact local0_054 lt
          · exact local0_061 lt
          · exact local0_065 lt
          · exact local0_066 lt
          · exact local0_068 lt
          · exact local0_074 lt
          · exact local0_075 lt
          · exact local0_076 lt
          · exact local0_078 lt
          · exact local0_079 lt
          · exact local0_084 lt
          · exact local0_087 lt
          · exact local0_089 lt
          · exact local0_094 lt
      | cons b rt =>
          rcases a with ⟨r0,s0⟩
          rcases b with ⟨r1,s1⟩
          simp [context,contexts0] at h
          rcases h with ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
          · exact local0_007 lt rt
          · exact local0_008 lt rt
          · exact local0_010 lt rt
          · exact local0_011 lt rt
          · exact local0_012 lt rt
          · exact local0_017 lt rt
          · exact local0_018 lt rt
          · exact local0_020 lt rt
          · exact local0_021 lt rt
          · exact local0_022 lt rt
          · exact local0_023 lt rt
          · exact local0_024 lt rt
          · exact local0_025 lt rt
          · exact local0_026 lt rt
          · exact local0_027 lt rt
          · exact local0_033 lt rt
          · exact local0_034 lt rt
          · exact local0_035 lt rt
          · exact local0_036 lt rt
          · exact local0_037 lt rt
          · exact local0_039 lt rt
          · exact local0_041 lt rt
          · exact local0_042 lt rt
          · exact local0_043 lt rt
          · exact local0_044 lt rt
          · exact local0_045 lt rt
          · exact local0_046 lt rt
          · exact local0_047 lt rt
          · exact local0_048 lt rt
          · exact local0_050 lt rt
          · exact local0_051 lt rt
          · exact local0_052 lt rt
          · exact local0_055 lt rt
          · exact local0_056 lt rt
          · exact local0_057 lt rt
          · exact local0_058 lt rt
          · exact local0_059 lt rt
          · exact local0_060 lt rt
          · exact local0_062 lt rt
          · exact local0_063 lt rt
          · exact local0_064 lt rt
          · exact local0_069 lt rt
          · exact local0_070 lt rt
          · exact local0_071 lt rt
          · exact local0_072 lt rt
          · exact local0_073 lt rt
          · exact local0_080 lt rt
          · exact local0_081 lt rt
          · exact local0_082 lt rt
          · exact local0_083 lt rt
          · exact local0_085 lt rt
          · exact local0_086 lt rt
          · exact local0_088 lt rt
          · exact local0_090 lt rt
          · exact local0_091 lt rt
          · exact local0_092 lt rt
          · exact local0_093 lt rt
          · exact local0_095 lt rt
          · exact local0_096 lt rt
          · exact local0_097 lt rt
          · exact local0_098 lt rt
          · exact local0_099 lt rt
          · exact local0_100 lt rt
          · exact local0_101 lt rt

theorem local1_000 : Realizes true [] [] := by
  intro p hp
  change some (⟨[],[(2,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_001 : Realizes true [] [(2,4)] := by
  intro p hp
  change some (⟨[0,2],[(1,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_002 (lt : List Nat) : Realizes true (0::lt) [(1,2)] := by
  intro p hp
  change some (⟨[4],[],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_003 (lt : List Nat) : Realizes true (4::lt) [] := by
  intro p hp
  change some (⟨[],[(6,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_004 (lt : List Nat) : Realizes true (2::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(4,4),(1,4)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_005 (rt : List Block) : Realizes true [] ((4,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,0,2],[(1,3),(1,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_006 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,3)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(6,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_007 (lt : List Nat) : Realizes true (0::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(2,4),(1,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_008 (lt : List Nat) (rt : List Block) : Realizes true (2::lt) ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,4],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_009 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,2)::(1,4)::rt) := by
  intro p hp
  change some (⟨[4],[(0,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_010 (lt : List Nat) : Realizes true (4::lt) [(0,4)] := by
  intro p hp
  change some (⟨[],[(7,2)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_011 (lt : List Nat) : Realizes true (4::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(6,4),(2,2)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_012 (rt : List Block) : Realizes true [] ((6,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(1,4),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_013 (rt : List Block) : Realizes true [] ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,2],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_014 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((0,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(7,2),(2,2)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_015 (lt : List Nat) (rt : List Block) : Realizes true (2::lt) ((7,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(4,4),(2,2),(2,2)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_016 (rt : List Block) : Realizes true [] ((4,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,0,2],[(1,3),(2,2)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_017 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,3)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(7,2)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_018 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((7,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(2,2),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_019 (lt : List Nat) (rt : List Block) : Realizes true (2::lt) ((2,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,4],[(1,2),(2,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_020 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[4],[(1,2)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_021 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((1,2)::(2,2)::rt) := by
  intro p hp
  change some (⟨[8],[(1,2)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_022 (lt : List Nat) : Realizes true (8::lt) [(1,2)] := by
  intro p hp
  change some (⟨[12],[],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_023 (lt : List Nat) : Realizes true (12::lt) [] := by
  intro p hp
  change some (⟨[],[(14,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_024 (lt : List Nat) : Realizes true (4::lt) [(14,4)] := by
  intro p hp
  change some (⟨[],[(6,4),(9,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_025 (rt : List Block) : Realizes true [] ((6,4)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(1,4),(9,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_026 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((0,4)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(7,2),(9,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_027 (lt : List Nat) (rt : List Block) : Realizes true (2::lt) ((7,2)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(4,4),(2,2),(9,4)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_028 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((7,2)::(9,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(2,2),(9,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_029 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((1,2)::(9,4)::rt) := by
  intro p hp
  change some (⟨[8],[(8,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_030 (lt : List Nat) : Realizes true (8::lt) [(8,4)] := by
  intro p hp
  change some (⟨[],[(10,4),(3,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_031 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((10,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(6,4),(5,4),(3,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_032 (rt : List Block) : Realizes true [] ((6,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(1,4),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_033 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((0,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(7,2),(5,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_034 (lt : List Nat) (rt : List Block) : Realizes true (2::lt) ((7,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(4,4),(2,2),(5,4)],15⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_035 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((7,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(2,2),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_036 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((1,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[8],[(4,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_037 (lt : List Nat) (rt : List Block) : Realizes true (8::lt) ((4,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[0,0,10],[(1,3),(3,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_038 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,3)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_039 (lt : List Nat) : Realizes true (0::lt) [(8,4)] := by
  intro p hp
  change some (⟨[],[(2,4),(3,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_040 (lt : List Nat) (rt : List Block) : Realizes true (10::lt) ((2,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[0,12],[(1,2),(3,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_041 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,2)::(3,4)::rt) := by
  intro p hp
  change some (⟨[4],[(2,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_042 (lt : List Nat) : Realizes true (4::lt) [(2,4)] := by
  intro p hp
  change some (⟨[0,6],[(1,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_043 (lt : List Nat) : Realizes true (6::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(8,4),(1,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_044 (lt : List Nat) (rt : List Block) : Realizes true (12::lt) ((8,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(14,4),(3,4),(1,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_045 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((14,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(6,4),(9,4),(3,4)],17⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_046 (lt : List Nat) (rt : List Block) : Realizes true (8::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(3,4),(3,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_047 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(3,4),(3,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_048 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((2,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(3,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_049 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_050 (lt : List Nat) : Realizes true (6::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(8,4),(2,2)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_051 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((8,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(3,4),(2,2)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_052 (lt : List Nat) (rt : List Block) : Realizes true (12::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(14,4),(3,4),(3,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_053 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((2,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(2,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_054 (lt : List Nat) : Realizes true (4::lt) [(1,2)] := by
  intro p hp
  change some (⟨[8],[],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_055 (lt : List Nat) : Realizes true (8::lt) [] := by
  intro p hp
  change some (⟨[],[(10,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_056 (lt : List Nat) : Realizes true (6::lt) [(10,4)] := by
  intro p hp
  change some (⟨[],[(8,4),(5,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_057 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((8,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(3,4),(5,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_058 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((8,4)::(3,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(3,4),(3,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_059 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((2,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[0,6],[(1,2),(5,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_060 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,2)::(5,4)::rt) := by
  intro p hp
  change some (⟨[4],[(4,4)],4⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_061 (lt : List Nat) : Realizes true (4::lt) [(4,4)] := by
  intro p hp
  change some (⟨[0,0,6],[(1,3)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_062 (lt : List Nat) : Realizes true (0::lt) [(1,3)] := by
  intro p hp
  change some (⟨[],[],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_063 (lt : List Nat) : Realizes true (0::lt) [] := by
  intro p hp
  change some (⟨[],[(2,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_064 (lt : List Nat) : Realizes true (6::lt) [(2,4)] := by
  intro p hp
  change some (⟨[0,8],[(1,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_065 (lt : List Nat) : Realizes true (8::lt) [(6,4)] := by
  intro p hp
  change some (⟨[],[(10,4),(1,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_066 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((10,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(5,4),(1,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_067 (lt : List Nat) (rt : List Block) : Realizes true (12::lt) ((8,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(14,4),(3,4),(5,4)],25⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_068 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((4,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,0,6],[(1,3),(1,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_069 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((2,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[0,8],[(1,2),(1,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_070 (lt : List Nat) : Realizes true (8::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(10,4),(2,2)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_071 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((10,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(5,4),(2,2)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_072 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((4,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,0,6],[(1,3),(2,2)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_073 (lt : List Nat) : Realizes true (0::lt) [(7,2)] := by
  intro p hp
  change some (⟨[],[(2,4),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_074 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((2,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[0,8],[(1,2),(2,2)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_075 (lt : List Nat) : Realizes true (8::lt) [(10,4)] := by
  intro p hp
  change some (⟨[],[(10,4),(5,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_076 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((10,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(8,4),(5,4),(5,4)],19⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_077 (lt : List Nat) (rt : List Block) : Realizes true (4::lt) ((4,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[0,0,6],[(1,3),(5,4)],8⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_078 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((1,3)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4)],9⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_079 (lt : List Nat) : Realizes true (0::lt) [(10,4)] := by
  intro p hp
  change some (⟨[],[(2,4),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_080 (lt : List Nat) (rt : List Block) : Realizes true (6::lt) ((2,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[0,8],[(1,2),(5,4)],5⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_081 (lt : List Nat) (rt : List Block) : Realizes true (8::lt) ((10,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(5,4),(1,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_082 (lt : List Nat) (rt : List Block) : Realizes true (8::lt) ((10,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(5,4),(2,2)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_083 (lt : List Nat) (rt : List Block) : Realizes true (8::lt) ((10,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(10,4),(5,4),(5,4)],21⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_084 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((10,4)::(1,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(5,4),(1,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_085 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((10,4)::(2,2)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(5,4),(2,2)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem local1_086 (lt : List Nat) (rt : List Block) : Realizes true (0::lt) ((10,4)::(5,4)::rt) := by
  intro p hp
  change some (⟨[],[(2,4),(5,4),(5,4)],13⟩ : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

theorem bridge1 (l : List Nat) (r : List Block) (hs : Good cert1 (l,r)) : Realizes true l r := by
  have h : context l r ∈ contexts1 := context_mem true l r hs
  cases l with
  | nil =>
    cases r with
    | nil =>
        simp [context,contexts1] at h
        exact local1_000
    | cons a t =>
      cases t with
      | nil =>
          rcases a with ⟨r0,s0⟩
          simp [context,contexts1] at h
          rcases h with ⟨rfl,rfl⟩
          exact local1_001
      | cons b rt =>
          rcases a with ⟨r0,s0⟩
          rcases b with ⟨r1,s1⟩
          simp [context,contexts1] at h
          rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
          · exact local1_005 rt
          · exact local1_012 rt
          · exact local1_013 rt
          · exact local1_016 rt
          · exact local1_025 rt
          · exact local1_032 rt
  | cons k lt =>
    cases r with
    | nil =>
        simp [context,contexts1] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact local1_003 lt
        · exact local1_023 lt
        · exact local1_055 lt
        · exact local1_063 lt
    | cons a t =>
      cases t with
      | nil =>
          rcases a with ⟨r0,s0⟩
          simp [context,contexts1] at h
          rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
          · exact local1_002 lt
          · exact local1_004 lt
          · exact local1_007 lt
          · exact local1_010 lt
          · exact local1_011 lt
          · exact local1_022 lt
          · exact local1_024 lt
          · exact local1_030 lt
          · exact local1_039 lt
          · exact local1_042 lt
          · exact local1_043 lt
          · exact local1_050 lt
          · exact local1_054 lt
          · exact local1_056 lt
          · exact local1_061 lt
          · exact local1_062 lt
          · exact local1_064 lt
          · exact local1_065 lt
          · exact local1_070 lt
          · exact local1_073 lt
          · exact local1_075 lt
          · exact local1_079 lt
      | cons b rt =>
          rcases a with ⟨r0,s0⟩
          rcases b with ⟨r1,s1⟩
          simp [context,contexts1] at h
          rcases h with ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
          · exact local1_006 lt rt
          · exact local1_008 lt rt
          · exact local1_009 lt rt
          · exact local1_014 lt rt
          · exact local1_015 lt rt
          · exact local1_017 lt rt
          · exact local1_018 lt rt
          · exact local1_019 lt rt
          · exact local1_020 lt rt
          · exact local1_021 lt rt
          · exact local1_026 lt rt
          · exact local1_027 lt rt
          · exact local1_028 lt rt
          · exact local1_029 lt rt
          · exact local1_031 lt rt
          · exact local1_033 lt rt
          · exact local1_034 lt rt
          · exact local1_035 lt rt
          · exact local1_036 lt rt
          · exact local1_037 lt rt
          · exact local1_038 lt rt
          · exact local1_040 lt rt
          · exact local1_041 lt rt
          · exact local1_044 lt rt
          · exact local1_045 lt rt
          · exact local1_046 lt rt
          · exact local1_047 lt rt
          · exact local1_048 lt rt
          · exact local1_049 lt rt
          · exact local1_051 lt rt
          · exact local1_052 lt rt
          · exact local1_053 lt rt
          · exact local1_057 lt rt
          · exact local1_058 lt rt
          · exact local1_059 lt rt
          · exact local1_060 lt rt
          · exact local1_066 lt rt
          · exact local1_067 lt rt
          · exact local1_068 lt rt
          · exact local1_069 lt rt
          · exact local1_071 lt rt
          · exact local1_072 lt rt
          · exact local1_074 lt rt
          · exact local1_076 lt rt
          · exact local1_077 lt rt
          · exact local1_078 lt rt
          · exact local1_080 lt rt
          · exact local1_081 lt rt
          · exact local1_082 lt rt
          · exact local1_083 lt rt
          · exact local1_084 lt rt
          · exact local1_085 lt rt
          · exact local1_086 lt rt

theorem bridge (v : Bool) (l : List Nat) (r : List Block) (hs : Good (cert v) (l,r)) : Realizes v l r := by
  cases v
  · exact bridge0 l r hs
  · exact bridge1 l r hs

theorem live (v : Bool) (k : Nat) :
    ∃ (t : Nat) (s : Stacks) (z : Z0), k ≤ t ∧ Good (cert v) s ∧
      run0 (table v) t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg s) := by
  induction k with
  | zero =>
    exact ⟨0,([],[]),⟨0,[],[]⟩,by omega,good_start (plan v) (cert v) (checked v),rfl,⟨rfl,rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨t,⟨l,r⟩,z,ht,hg,hr,he⟩ := ih
    obtain ⟨p,hp,hg'⟩ := good_step (plan v) (cert v) (checked v) (l,r) hg
    obtain ⟨z',hn,hr',he'⟩ := bridge v l r hg p hp
    obtain ⟨w,hw,hew⟩ := equiv_run (table v) p.steps (equiv_symm he) hr'
    exact ⟨t+p.steps,execute p l r,w,by omega,hg',join0 hr hw,equiv_trans (equiv_symm hew) he'⟩

#print axioms bridge
#print axioms live

end BB6.Agent2Raw132LCRunBridge
