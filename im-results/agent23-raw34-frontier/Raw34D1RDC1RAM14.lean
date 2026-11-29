import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent23Raw34C1RA.M14
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where | lc | oneLC | oneRD

def e (s : Bool) : Fin 6 := if s then 5 else 4
def f (s : Bool) : Fin 6 := if s then 4 else 5
def turnCost : Variant → Nat
  | .lc => 13
  | .oneLC => 11
  | .oneRD => 9

def p (v : Variant) (s : Bool) : PartialMachine := fun x =>
  let q := x.1
  let b := x.2
  if q = e s then
    if b then some (some ⟨false,false,f s⟩)
    else some (some (match v with
      | .lc => ⟨false,false,2⟩
      | .oneLC => ⟨true,false,2⟩
      | .oneRD => ⟨true,true,3⟩))
  else if q = f s then
    if b then none else some (some ⟨true,false,1⟩)
  else match q.val,b with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨true,false,0⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 1,true => some (some ⟨false,false,e s⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨false,true,0⟩)
    | 3,false => some (some ⟨true,false,2⟩)
    | 3,true => some (some ⟨true,true,3⟩)
    | _,_ => none

def I : List Bool := [true,false,true]
def O : List Bool := [true,false,false]
def family (n : Nat) : Z0 := ⟨3,[false]++rep I (n+3),[]⟩

theorem first (v : Variant) (s : Bool) : run0 (p v s) 27 ⟨0,[],[]⟩ = some (family 0) := by cases v <;> cases s <;> decide

theorem prefix4 (v : Variant) (s : Bool) (L : List Bool) :
    run0 (p v s) 4 ⟨3,[false]++I++L,[]⟩ = some ⟨1,[true]++I++L,[]⟩ := by cases v <;> cases s <;> rfl

theorem leftOne (v : Variant) (s : Bool) (L R : List Bool) :
    run0 (p v s) 3 ⟨1,[true]++I++L,R⟩ = some ⟨1,[true]++L,O++R⟩ := by cases v <;> cases s <;> rfl

theorem turn (v : Variant) (s : Bool) (R : List Bool) :
    run0 (p v s) (turnCost v) ⟨1,[true],O++R⟩ = some ⟨1,[],O++O++R⟩ := by cases v <;> cases s <;> rfl

theorem initR (v : Variant) (s : Bool) (R : List Bool) :
    run0 (p v s) 3 ⟨1,[],O++R⟩ = some ⟨1,[false]++I,R⟩ := by cases v <;> cases s <;> rfl

theorem rightOne (v : Variant) (s : Bool) (L R : List Bool) :
    run0 (p v s) 3 ⟨1,[false]++L,O++R⟩ = some ⟨1,[false]++I++L,R⟩ := by cases v <;> cases s <;> rfl

theorem finish (v : Variant) (s : Bool) (L : List Bool) :
    run0 (p v s) 5 ⟨1,[false]++I++L,[]⟩ = some ⟨3,[false]++I++I++L,[]⟩ := by cases v <;> cases s <;> rfl

theorem growth (v : Variant) (s : Bool) (n : Nat) :
    run0 (p v s) (12*n+30+turnCost v) (family (2*n)) = some (family (2*n+2)) := by
  let k := 2*n+3
  have h1 : run0 (p v s) 4 (family (2*n)) = some ⟨1,[true]++rep I k,[]⟩ := by
    simpa only [family,k,rep,List.append_assoc] using prefix4 v s (rep I (2*n+2))
  have h2 : run0 (p v s) (3*k) ⟨1,[true]++rep I k,[]⟩ = some ⟨1,[true],rep O k⟩ := by
    simpa only [List.nil_append,List.append_nil] using sweepL (p v s) 1 [true] [] I O 3 (leftOne v s) k [] []
  have h3 : run0 (p v s) (turnCost v) ⟨1,[true],rep O k⟩ = some ⟨1,[],rep O (k+1)⟩ := by
    simpa only [k,rep,List.append_assoc] using turn v s (rep O (2*n+2))
  have h4 : run0 (p v s) 3 ⟨1,[],rep O (k+1)⟩ = some ⟨1,[false]++I,rep O k⟩ := by
    simpa only [rep] using initR v s (rep O k)
  have h5 : run0 (p v s) (3*k) ⟨1,[false]++I,rep O k⟩ = some ⟨1,[false]++rep I (k+1),[]⟩ := by
    have hh := sweepR (p v s) 1 [false] [] O I 3 (rightOne v s) k I []
    simpa only [List.nil_append,List.append_nil,List.append_assoc,rep_snoc I k,rep] using hh
  have h6 : run0 (p v s) 5 ⟨1,[false]++rep I (k+1),[]⟩ = some (family (2*n+2)) := by
    simpa only [family,k,rep,List.append_assoc,show 2*n+2+3=(2*n+3)+2 by omega] using finish v s (rep I k)
  have hh := join0 h1 (join0 h2 (join0 h3 (join0 h4 (join0 h5 h6))))
  have hc : 4+(3*k+(turnCost v+(3+(3*k+5)))) = 12*n+30+turnCost v := by dsimp [k]; omega
  simpa only [hc] using hh

theorem never (v : Variant) (s : Bool) (m : Machine) (hm : compatible (p v s) m) : NeverHalts m := by
  apply never_of_growth (p v s) (fun n => family (2*n)) 27 (fun n => 12*n+30+turnCost v)
  · exact first v s
  · intro n; omega
  · intro n
    simpa only [show 2*(n+1)=2*n+2 by omega] using growth v s n
  · exact hm
#print axioms growth
#print axioms never
end BB6.Agent23Raw34C1RA.M14
