import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE0LACommon
open BB6Coverage BB6Coverage.Agent31Pump

def table1316 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

theorem forward1316 (L R : List Bool) :
    run0 table1316 5 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨0,false::false::true::true::L,false::R⟩ := by rfl

theorem reverse1316 (L R : List Bool) :
    run0 table1316 3 ⟨0,true::true::false::true::L,R⟩ =
      some ⟨0,true::L,false::false::true::R⟩ := by rfl

def table1325 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

theorem forward1325 (L R : List Bool) :
    run0 table1325 5 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨0,false::false::true::true::L,false::R⟩ := by rfl

theorem reverse1325 (L R : List Bool) :
    run0 table1325 3 ⟨0,true::true::false::true::L,R⟩ =
      some ⟨0,true::L,false::false::true::R⟩ := by rfl

def table1333 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

theorem forward1333 (L R : List Bool) :
    run0 table1333 5 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨0,false::false::true::true::L,false::R⟩ := by rfl

theorem reverse1333 (L R : List Bool) :
    run0 table1333 3 ⟨0,true::true::false::true::L,R⟩ =
      some ⟨0,true::L,false::false::true::R⟩ := by rfl

def table1396 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | _,_ => none

theorem forward1396 (L R : List Bool) :
    run0 table1396 5 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨0,false::false::true::true::L,false::R⟩ := by rfl

theorem reverse1396 (L R : List Bool) :
    run0 table1396 3 ⟨0,true::true::false::true::L,R⟩ =
      some ⟨0,true::L,false::false::true::R⟩ := by rfl

theorem seed1316 : run0 table1316 10 ⟨0,[],[]⟩ = some ⟨0,[],[false,true,false,false,true]⟩ := by rfl
theorem seed1325 : run0 table1325 10 ⟨0,[],[]⟩ = some ⟨0,[],[false,true,false,false,true]⟩ := by rfl
theorem seed1333 : run0 table1333 10 ⟨0,[],[]⟩ = some ⟨0,[],[false,true,false,false,true]⟩ := by rfl
theorem seed1396 : run0 table1396 10 ⟨0,[],[]⟩ = some ⟨0,[],[false,true,false,false,true]⟩ := by rfl

end BB6.Agent25Raw55X0LE0LACommon
