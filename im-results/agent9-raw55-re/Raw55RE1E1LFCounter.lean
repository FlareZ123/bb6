import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55RE1E1LF
open BB6Coverage BB6Coverage.Agent31Pump

/-- All six remaining frozen E1=1RE/E0=1LF leaves. Only A1 varies;
    B1 is absent in every partial table. -/
inductive Variant where
  | m1050 | m1051 | m1052 | m1054 | m1055 | m1057
  deriving DecidableEq

def a1 : Variant → Move
  | .m1050 => ⟨false,false,0⟩
  | .m1051 => ⟨false,false,5⟩
  | .m1052 => ⟨false,true,5⟩
  | .m1054 => ⟨true,true,0⟩
  | .m1055 => ⟨true,true,1⟩
  | .m1057 => ⟨true,true,5⟩

def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (a1 v))
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def inc : List Bool → List Bool
  | [] => [true]
  | false::ds => true::ds
  | true::ds => false::inc ds

def carries : List Bool → Nat
  | [] => 0
  | false::_ => 0
  | true::ds => 1+carries ds

/-- Common 25-step preparation. It never uses A1, regardless of tails. -/
theorem enter (v : Variant) (L R : List Bool) :
    run0 (table v) 25 ⟨1,[false,true,true,false]++L,[false,false,false]++R⟩ =
      some ⟨4,[true,true,true,true,true,false,false]++L,R⟩ := by
  rfl

theorem clearOne (v : Variant) (L R : List Bool) :
    run0 (table v) 1 ⟨5,true::L,R⟩ = some ⟨5,L,false::R⟩ := by rfl

theorem finishCap (v : Variant) (L R : List Bool) :
    run0 (table v) 2 ⟨5,false::false::L,false::false::R⟩ =
      some ⟨1,false::true::true::false::L,R⟩ := by rfl

theorem finish (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) (k+7) ⟨5,rep [true] (k+5)++false::false::L,true::R⟩ =
      some ⟨1,false::true::true::false::L,rep [false] (k+3)++true::R⟩ := by
  have hs : run0 (table v) (k+5) ⟨5,rep [true] (k+5)++false::false::L,true::R⟩ =
      some ⟨5,false::false::L,rep [false] (k+5)++true::R⟩ := by
    simpa only [Nat.one_mul,List.nil_append,List.singleton_append] using
      sweepL (table v) 5 [] [] [true] [false] 1 (clearOne v) (k+5) (false::false::L) (true::R)
  have hc := finishCap v L (rep [false] (k+3)++true::R)
  have h := join0 hs hc
  exact h

theorem turnZero (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) 2 ⟨4,rep [true] (k+5)++false::false::L,false::R⟩ =
      some ⟨5,rep [true] (k+5)++false::false::L,true::R⟩ := by rfl

theorem turnBlank (v : Variant) (k : Nat) (L : List Bool) :
    run0 (table v) 2 ⟨4,rep [true] (k+5)++false::false::L,[]⟩ =
      some ⟨5,rep [true] (k+5)++false::false::L,[true]⟩ := by rfl

theorem carryOne (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) 1 ⟨4,rep [true] (k+5)++false::false::L,true::R⟩ =
      some ⟨4,rep [true] ((k+1)+5)++false::false::L,R⟩ := by rfl

/-- E scans the leading one digits and F clears them on return.
    The untouched left suffix is completely arbitrary. The empty-digit
    case extends the binary word into a genuine blank. -/
theorem carryAux (v : Variant) (ds : List Bool) (k : Nat) (L : List Bool) :
    run0 (table v) (9+k+2*carries ds)
      ⟨4,rep [true] (k+5)++false::false::L,ds⟩ =
      some ⟨1,false::true::true::false::L,rep [false] (k+3)++inc ds⟩ := by
  induction ds generalizing k with
  | nil =>
    have h := join0 (turnBlank v k L) (finish v k L [])
    rw [show 9+k+2*carries [] = 2+(k+7) by simp [carries]; omega]
    exact h
  | cons b ds ih =>
    cases b with
    | false =>
      have h := join0 (turnZero v k L ds) (finish v k L ds)
      rw [show 9+k+2*carries (false::ds) = 2+(k+7) by simp [carries]; omega]
      exact h
    | true =>
      have h := join0 (carryOne v k L ds) (ih (k+1))
      have ha : rep [false] ((k+1)+3)++inc ds =
          rep [false] (k+3)++false::inc ds := by
        rw [show (k+1)+3 = (k+3)+1 by omega,rep,List.append_assoc]
        rw [← List.append_assoc, ← rep_snoc [false] (k+3), List.append_assoc]
        rfl
      rw [ha] at h
      rw [show 9+k+2*carries (true::ds) = 1+(9+(k+1)+2*carries ds) by simp [carries]; omega]
      exact h

theorem advance (v : Variant) (ds L : List Bool) :
    run0 (table v) (34+2*carries ds)
      ⟨1,[false,true,true,false]++L,[false,false,false]++ds⟩ =
      some ⟨1,[false,true,true,false]++L,[false,false,false]++inc ds⟩ := by
  have h := join0 (enter v L ds) (carryAux v ds 0 L)
  rw [show 34+2*carries ds = 25+(9+0+2*carries ds) by omega]
  exact h

def leftSuffix : Variant → List Bool
  | .m1050 | .m1051 => []
  | .m1052 => [true,false,true,true,true,true,true,false]
  | .m1054 | .m1055 | .m1057 => [true,true,true,true,true,false]

def seed : Variant → List Bool
  | .m1050 => [false,false,false,false,true]
  | .m1051 => [false,false,false,false,false,true]
  | .m1052 | .m1055 => [true]
  | .m1054 => [false,true]
  | .m1057 => [false,false,true]

def entry : Variant → Nat
  | .m1050 => 100
  | .m1051 => 104
  | .m1052 => 88
  | .m1054 => 90
  | .m1055 => 86
  | .m1057 => 94

def word (v : Variant) : Nat → List Bool
  | 0 => seed v
  | n+1 => inc (word v n)

def family (v : Variant) (n : Nat) : Z0 :=
  ⟨1,[false,true,true,false]++leftSuffix v,[false,false,false]++word v n⟩

def cost (v : Variant) (n : Nat) : Nat := 34+2*carries (word v n)

theorem first (v : Variant) :
    run0 (table v) (entry v) ⟨0,[],[]⟩ = some (family v 0) := by
  cases v <;> rfl

theorem positive (v : Variant) (n : Nat) : 0 < cost v n := by unfold cost; omega

theorem growth (v : Variant) (n : Nat) :
    run0 (table v) (cost v n) (family v n) = some (family v (n+1)) :=
  advance v (word v n) (leftSuffix v)

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (family v) (entry v) (cost v) (first v) (positive v) (growth v) m hm

#print axioms first
#print axioms advance
#print axioms never
end BB6.Agent9Raw55RE1E1LF
