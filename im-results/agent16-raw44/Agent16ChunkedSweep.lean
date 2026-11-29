import Agent16PackedSweep
namespace BB6Coverage.Agent31Pump.Auto.Packed.Chunked
open BB6Coverage Agent31Pump Auto Packed

def bits (s : String) : List Bool := s.toList.map (· == '1')
def word : List String → Word
  | [] => .lit []
  | [s] => .lit (bits s)
  | p::b::rest => .periodic (bits p) (bits b) (word rest)

def config (q : Fin 6) (l r : List String) : PZ := ⟨q,word l,word r⟩

structure Chunk where
  ops : List Op
  out : Result

inductive Chain (p : PartialMachine) : PZ → List Chunk → Prop where
  | nil (z : PZ) : Chain p z []
  | cons {z : PZ} {c : Chunk} {cs : List Chunk} :
      Packed.run p c.ops z = some c.out → Chain p c.out.z cs → Chain p z (c::cs)

def sumA : List Chunk → Nat
  | [] => 0
  | c::cs => c.out.a + sumA cs

def sumB : List Chunk → Nat
  | [] => 0
  | c::cs => c.out.b + sumB cs

def last : PZ → List Chunk → PZ
  | z,[] => z
  | _,c::cs => last c.out.z cs

theorem sound {p : PartialMachine} {z : PZ} {cs : List Chunk} (h : Chain p z cs) (n : Nat) :
    run0 p (sumA cs*n+sumB cs) (z.eval n) = some ((last z cs).eval n) := by
  induction h with
  | nil z => simp [sumA,sumB,last,run0]
  | @cons z c cs h₁ h₂ ih =>
    have H := join0 (run_sound p c.ops h₁ n) ih
    simpa [sumA,sumB,last,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem never (p : PartialMachine) (z : PZ) (cs : List Chunk) (entry increment : Nat)
    (hc : Chain p z cs) (hf : run0 p entry ⟨0,[],[]⟩ = some (z.eval 0))
    (hp : 0 < sumB cs) (hg : (last z cs).norm = (z.grow increment).norm)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_growth p (fun k => z.eval (increment*k)) entry
    (fun k => sumA cs*(increment*k)+sumB cs) _ _ _ m hm
  · simpa using hf
  · intro k; omega
  · intro k
    have h := sound hc (increment*k)
    have hn := congrArg (fun t : PZ => t.eval (increment*k)) hg
    rw [PZ.norm_sound,PZ.norm_sound,PZ.grow_sound] at hn
    rw [hn] at h
    simpa only [Nat.mul_succ,Nat.add_comm] using h

#print axioms never
end BB6Coverage.Agent31Pump.Auto.Packed.Chunked
