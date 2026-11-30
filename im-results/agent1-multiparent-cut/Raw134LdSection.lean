import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134Ld
open BB6Coverage.Agent31Pump

def p (lc : Bool) : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,0⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,1⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,true,4⟩)
  | (3,true) => some (some ⟨true,true,0⟩)
  | (4,false) => some (some ⟨false,true,5⟩)
  | (4,true) => some (some ⟨true,false,0⟩)
  | (5,false) => some (some ⟨true,false,3⟩)
  | (5,true) => some (some (if lc then ⟨true,false,2⟩ else ⟨true,true,0⟩))
  | _ => none

def cfg (L R : List Bool) : Z0 := ⟨2,false::L,R⟩

theorem first (lc : Bool) : run0 (p lc) 2 ⟨0,[],[]⟩ = some (cfg [true,true] []) := rfl

theorem preB1 (lc b : Bool) (L V : List Bool) :
    run0 (p lc) 6 (cfg L (b::true::V)) =
      some ⟨1,true::L,false::true::V⟩ := by
  cases lc <;> cases b <;> rfl

theorem preB0 (lc : Bool) (L V : List Bool) :
    run0 (p lc) 10 (cfg L (false::false::false::V)) =
      some ⟨1,true::L,false::true::true::V⟩ := by
  cases lc <;> rfl

theorem sweepExplicit (lc : Bool) (n : Nat) (U R : List Bool) :
    run0 (p lc) (n+2) ⟨1,true::(rep [true] n ++ false::U),R⟩ =
      some (cfg (true::U) (rep [false] n ++ R)) := by
  have h := sweepL (p lc) 1 [true] [] [true] [false] 1 (by intro L R; rfl) n (false::U) R
  have h' : run0 (p lc) n ⟨1,true::(rep [true] n ++ false::U),R⟩ =
      some ⟨1,true::false::U,rep [false] n ++ R⟩ := by simpa using h
  have g : run0 (p lc) 2 ⟨1,true::false::U,rep [false] n ++ R⟩ =
      some (cfg (true::U) (rep [false] n ++ R)) := rfl
  exact join0 h' g

theorem sweepBlank (lc : Bool) (n : Nat) (R : List Bool) :
    run0 (p lc) (n+2) ⟨1,true::rep [true] n,R⟩ =
      some (cfg [true] (rep [false] n ++ R)) := by
  have h := sweepL (p lc) 1 [true] [] [true] [false] 1 (by intro L R; rfl) n [] R
  have h' : run0 (p lc) n ⟨1,true::rep [true] n,R⟩ =
      some ⟨1,[true],rep [false] n ++ R⟩ := by simpa using h
  have g : run0 (p lc) 2 ⟨1,[true],rep [false] n ++ R⟩ =
      some (cfg [true] (rep [false] n ++ R)) := rfl
  exact join0 h' g

theorem r101 (lc : Bool) (L V : List Bool) :
    run0 (p lc) 7 (cfg L (true::false::true::V)) =
      some (cfg (true::L) (false::false::V)) := by cases lc <;> rfl

theorem r1000 (lc : Bool) (L V : List Bool) :
    run0 (p lc) 4 (cfg L (true::false::false::false::V)) =
      some (cfg (true::true::true::false::L) V) := by cases lc <;> rfl

theorem gate1001 (lc : Bool) (L V : List Bool) :
    run0 (p lc) 4 (cfg L (true::false::false::true::V)) =
      some ⟨2,true::true::true::true::false::L,V⟩ := by cases lc <;> rfl

theorem ra0011 (L V : List Bool) :
    run0 (p false) 11 (cfg L (false::false::true::true::V)) =
      some (cfg (true::L) (false::false::true::V)) := rfl

theorem ra00101 (L V : List Bool) :
    run0 (p false) 9 (cfg L (false::false::true::false::true::V)) =
      some (cfg (true::true::false::L) (false::false::V)) := rfl

theorem ra001000 (L V : List Bool) :
    run0 (p false) 6 (cfg L (false::false::true::false::false::V)) =
      some (cfg (true::true::true::false::true::false::L) V) := rfl

theorem ra001001 (L V : List Bool) :
    run0 (p false) 6 (cfg L (false::false::true::false::false::true::V)) =
      some ⟨2,true::true::true::true::false::true::false::L,V⟩ := rfl

theorem lc001 (L V : List Bool) :
    run0 (p true) 4 (cfg L (false::false::true::V)) =
      some (cfg (true::false::L) (true::V)) := rfl

#print axioms first
#print axioms preB1
#print axioms preB0
#print axioms sweepExplicit
#print axioms sweepBlank
#print axioms r101
#print axioms r1000
#print axioms gate1001
#print axioms ra0011
#print axioms ra00101
#print axioms ra001000
#print axioms ra001001
#print axioms lc001
end BB6Coverage.Agent1Raw134Ld
