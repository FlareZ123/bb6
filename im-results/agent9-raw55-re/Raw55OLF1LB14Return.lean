import SweepPumping
import OneHoleFirstQuery

namespace BB6.Agent9Raw55OLF1LB14
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump

/-- Exact frozen OLF1LB/14; F1 is unassigned. -/
def table : PartialMachine := fromCodes [7,19,11,0,13,1,14,17,4,20,6,24]

/-- Marked B-section rewrites; the arbitrary untouched tape contexts are explicit. -/
theorem ret0 (L R : List Bool) :
    run0 table 7 ⟨1,false::false::L,false::false::R⟩ = some ⟨1,false::L,true::false::true::R⟩ := by rfl

theorem ret1 (L R : List Bool) :
    run0 table 7 ⟨1,false::true::L,false::false::R⟩ = some ⟨1,true::L,true::false::true::R⟩ := by rfl

theorem ret2 (L R : List Bool) :
    run0 table 4 ⟨1,false::L,false::true::false::R⟩ = some ⟨1,false::false::true::L,false::R⟩ := by rfl

theorem ret3 (L R : List Bool) :
    run0 table 5 ⟨1,false::L,false::true::true::R⟩ = some ⟨1,false::true::L,true::false::R⟩ := by rfl

theorem ret4 (L R : List Bool) :
    run0 table 3 ⟨1,false::L,true::false::false::R⟩ = some ⟨1,false::true::false::true::L,R⟩ := by rfl

theorem ret5 (L R : List Bool) :
    run0 table 3 ⟨1,false::L,true::false::true::R⟩ = some ⟨1,true::true::false::true::L,R⟩ := by rfl

theorem ret6 (L R : List Bool) :
    run0 table 4 ⟨1,false::L,true::true::false::R⟩ = some ⟨1,true::false::true::L,false::R⟩ := by rfl

theorem ret7 (L R : List Bool) :
    run0 table 2 ⟨1,true::false::L,R⟩ = some ⟨1,false::true::L,R⟩ := by rfl

theorem ret8 (L R : List Bool) :
    run0 table 3 ⟨1,true::true::L,R⟩ = some ⟨1,true::L,false::R⟩ := by rfl

/-- Arbitrarily long carry: one written zero per leftward move of the B section. -/
theorem carry (k : Nat) (L R : List Bool) :
    run0 table (3*k) ⟨1,true::(rep [true] k++L),R⟩ =
      some ⟨1,true::L,rep [false] k++R⟩ := by
  have one (A C : List Bool) :
      run0 table 3 ⟨1,[true]++[true]++A,C⟩ =
        some ⟨1,[true]++A,[false]++C⟩ := by rfl
  simpa only [List.singleton_append,List.nil_append,List.cons_append] using
    sweepL table 1 [true] [] [true] [false] 3 one k L R

#print axioms ret0
#print axioms ret1
#print axioms ret2
#print axioms ret3
#print axioms ret4
#print axioms ret5
#print axioms ret6
#print axioms ret7
#print axioms ret8
#print axioms carry
end BB6.Agent9Raw55OLF1LB14
