import SweepPumping

namespace BB6.Agent32Raw30OneLBQuadGrowth
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | rb | rc | rd0 | rd1
  deriving DecidableEq

def fmove : Variant → Move
  | .rb => ⟨false,true,1⟩
  | .rc => ⟨false,true,2⟩
  | .rd0 => ⟨false,true,3⟩
  | .rd1 => ⟨true,true,3⟩

-- A1 is the sole unspecified transition.
def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some (fmove v))
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def O (n : Nat) : List Bool := rep [true] n
def Z (n : Nat) : List Bool := rep [false] n

theorem z_shift (n : Nat) (L : List Bool) :
    Z n ++ false :: L = Z (n+1) ++ L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: (Z n ++ false :: L) = false :: (Z (n+1) ++ L)
    rw [ih]

def family (n : Nat) : Z0 := ⟨0, [], false::false::O (2*n+3)⟩

def cost : Variant → Nat → Nat
  | .rb, n => 8*n+17
  | .rc, n => 6*n+15
  | .rd0, n => 16*n+25
  | .rd1, n => 12*n+21

theorem entry (v : Variant) :
    run0 (table v) 13 ⟨0,[],[]⟩ = some (family 0) := by
  cases v <;> rfl

theorem prep (v : Variant) (R : List Bool) :
    run0 (table v) 5 ⟨0,[],false::false::true::true::R⟩ =
      some ⟨5,[false,false,true,true],false::R⟩ := by
  cases v <;> rfl

theorem pairDrain (v : Variant) (c d : Nat)
    (step : ∀ L R : List Bool,
      run0 (table v) c ⟨5,false::L,false::true::true::true::R⟩ =
        some ⟨5,false::false::false::L,false::true::R⟩)
    (finish : ∀ L : List Bool,
      run0 (table v) d ⟨5,false::L,[false,true]⟩ =
        some ⟨4,false::false::false::false::L,[]⟩)
    (n : Nat) (L : List Bool) :
    run0 (table v) (c*n+d) ⟨5,false::L,false::true::O (2*n)⟩ =
      some ⟨4,Z (2*n+4)++L,[]⟩ := by
  induction n generalizing L with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add] using finish L
  | succ n ih =>
    have H := join0 (step L (O (2*n))) (ih (false::false::L))
    rw [z_shift,z_shift] at H
    rw [Nat.mul_succ, show c*n+c+d = c+(c*n+d) by omega,
      show 2*(n+1)=2*n+1+1 by omega,
      show (2*n+1+1)+4=(2*n+4)+1+1 by omega]
    exact H

theorem singleDrain (v : Variant) (c d : Nat)
    (step : ∀ L R : List Bool,
      run0 (table v) c ⟨5,false::L,false::true::R⟩ =
        some ⟨5,false::false::L,false::R⟩)
    (finish : ∀ L : List Bool,
      run0 (table v) d ⟨5,false::L,[false]⟩ =
        some ⟨4,false::false::false::L,[]⟩)
    (n : Nat) (L : List Bool) :
    run0 (table v) (c*n+d) ⟨5,false::L,false::O n⟩ =
      some ⟨4,Z (n+3)++L,[]⟩ := by
  induction n generalizing L with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add] using finish L
  | succ n ih =>
    have H := join0 (step L (O n)) (ih (false::L))
    rw [z_shift] at H
    rw [Nat.mul_succ, show c*n+c+d=c+(c*n+d) by omega,
      show n+1+3=n+3+1 by omega]
    exact H

theorem exit (v : Variant) (R : List Bool) :
    run0 (table v) 2 ⟨4,[true,true],R⟩ =
      some ⟨0,[],false::false::R⟩ := by
  cases v <;> rfl

theorem sweepOut (v : Variant) (k : Nat) :
    run0 (table v) (k+2) ⟨4,Z k++[true,true],[]⟩ =
      some ⟨0,[],false::false::O k⟩ := by
  have H := sweepL (table v) 4 [] [] [false] [true] 1
    (by intro L R; cases v <;> rfl) k [true,true] []
  simp only [List.nil_append,List.append_nil,Nat.one_mul] at H
  exact join0 H (exit v (O k))

theorem pairReturn (v : Variant) (c d : Nat)
    (step : ∀ L R : List Bool,
      run0 (table v) c ⟨5,false::L,false::true::true::true::R⟩ =
        some ⟨5,false::false::false::L,false::true::R⟩)
    (finish : ∀ L : List Bool,
      run0 (table v) d ⟨5,false::L,[false,true]⟩ =
        some ⟨4,false::false::false::false::L,[]⟩)
    (n : Nat) :
    run0 (table v) (5+(c*n+d)+(2*n+5+2)) (family n) =
      some (family (n+1)) := by
  have H := pairDrain v c d step finish n [false,true,true]
  rw [z_shift] at H
  have J := join0 (prep v (O (2*n+1))) H
  have K := join0 J (sweepOut v (2*n+5))
  unfold family
  rw [show 2*(n+1)+3=2*n+5 by omega]
  exact K

theorem singleReturn (v : Variant) (c d : Nat)
    (step : ∀ L R : List Bool,
      run0 (table v) c ⟨5,false::L,false::true::R⟩ =
        some ⟨5,false::false::L,false::R⟩)
    (finish : ∀ L : List Bool,
      run0 (table v) d ⟨5,false::L,[false]⟩ =
        some ⟨4,false::false::false::L,[]⟩)
    (n : Nat) :
    run0 (table v) (5+(c*(2*n+1)+d)+(2*n+5+2)) (family n) =
      some (family (n+1)) := by
  have H := singleDrain v c d step finish (2*n+1) [false,true,true]
  rw [z_shift] at H
  have J := join0 (prep v (O (2*n+1))) H
  have K := join0 J (sweepOut v (2*n+5))
  unfold family
  rw [show 2*(n+1)+3=2*n+5 by omega]
  exact K

theorem growth (v : Variant) (n : Nat) :
    run0 (table v) (cost v n) (family n) = some (family (n+1)) := by
  cases v with
  | rb =>
    simpa only [cost, show 5+(6*n+5)+(2*n+5+2)=8*n+17 by omega] using
      pairReturn .rb 6 5 (by intro L R; rfl) (by intro L; rfl) n
  | rc =>
    simpa only [cost, show 5+(4*n+3)+(2*n+5+2)=6*n+15 by omega] using
      pairReturn .rc 4 3 (by intro L R; rfl) (by intro L; rfl) n
  | rd0 =>
    simpa only [cost, show 5+(7*(2*n+1)+6)+(2*n+5+2)=16*n+25 by omega] using
      singleReturn .rd0 7 6 (by intro L R; rfl) (by intro L; rfl) n
  | rd1 =>
    simpa only [cost, show 5+(5*(2*n+1)+4)+(2*n+5+2)=12*n+21 by omega] using
      singleReturn .rd1 5 4 (by intro L R; rfl) (by intro L; rfl) n

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 13 (cost v) (entry v)
    (by intro n; cases v <;> simp [cost] <;> omega) (growth v) m hm

namespace RB
def table : PartialMachine := BB6.Agent32Raw30OneLBQuadGrowth.table .rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLBQuadGrowth.never .rb m hm
end RB

namespace RC
def table : PartialMachine := BB6.Agent32Raw30OneLBQuadGrowth.table .rc
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLBQuadGrowth.never .rc m hm
end RC

namespace RD0
def table : PartialMachine := BB6.Agent32Raw30OneLBQuadGrowth.table .rd0
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLBQuadGrowth.never .rd0 m hm
end RD0

namespace RD1
def table : PartialMachine := BB6.Agent32Raw30OneLBQuadGrowth.table .rd1
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLBQuadGrowth.never .rd1 m hm
end RD1

#print axioms growth
#print axioms never

end BB6.Agent32Raw30OneLBQuadGrowth
