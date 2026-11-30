import D0EightFast
namespace BB6.Agent14Holdout11
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Finalize the accelerated certified parse using the same marker-seven
    or marker-thirteen sweep as certifiedFive. -/
def certifiedFiveFast (fuel s : Nat) : Option (FiveReturn s) :=
  if hs : s%2=1 then do
    let q ← parseCapFast fuel s
    match q with
    | ⟨false,c,x,h⟩ =>
      some ⟨c+84,16*x+15,by omega,by
        rw [show c+84=(c+30)+54 by omega,nrun_add,emptyLeftCapNormal (oddPositive s hs) h,Option.bind_some]
        simpa only [Nat.mul_zero,Nat.zero_add,push111100] using emptyLeftSeven 0 x⟩
    | ⟨true,c,x,h⟩ =>
      if hx : x%4=0 then
        some ⟨c+152,push111100 1 (16*(x/4)+15),by omega,by
          rw [show c+152=(c+64)+88 by omega,nrun_add,emptyLeftCapTerminal (oddPositive s hs) h,Option.bind_some]
          have g := emptyLeftSeven 1 (x/4)
          have he : pre 13 x=pre (6*1+7) (4*(x/4)) := by
            have h : x=4*(x/4) := by omega
            congr 1
          rw [←he] at g
          simpa only [show 34*1+54=88 by decide] using g⟩
      else none
  else none

/-- Each finite replay state carries a proof from the actual blank tape. -/
structure BlankFive where
  clock : Nat
  data : Nat
  sound : nrun clock blankN = some (d0 0 (pre 5 (4*data)))

def firstFive : BlankFive := ⟨77,15,fiveSeed⟩

def advanceFive (fuel : Nat) (z : BlankFive) : Option BlankFive := do
  let q ← certifiedFiveFast fuel z.data
  pure ⟨z.clock+q.clock,q.out,by rw [nrun_add,z.sound,Option.bind_some,q.sound]⟩

def replayFive (fuel : Nat) : Nat → BlankFive → Option BlankFive
  | 0,z => some z
  | n+1,z => do
    let u ← advanceFive fuel z
    replayFive fuel n u

theorem BlankFive.liveThrough (z : BlankFive) (n : Nat) (hn : n≤z.clock) :
    nrun n blankN ≠ none := by
  intro h
  have g := z.sound
  rw [show z.clock=n+(z.clock-n) by omega,nrun_add,h] at g
  contradiction

/-- Projection of a replay is executable without inspecting or evaluating
    any proof fields. -/
def replayReport (fuel n : Nat) : Option (Nat × Nat) :=
  (replayFive fuel n firstFive).map (fun z => (z.clock,z.data.log2+1))

#print axioms certifiedFiveFast
#print axioms replayFive
#print axioms BlankFive.liveThrough
end BB6.Agent14Holdout11
