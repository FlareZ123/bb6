import SweepPumping
namespace BB6.Agent32Raw30OneREOneLFR100_101
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table (v : Bool) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => if v then some (some ⟨true,true,4⟩) else some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

inductive Phase where
  | a (r : List Bool)
  | e (b : Bool) (n : Nat) (r : List Bool)

def leftA : List Bool := [false,true,false,true,true,true,false]
def leftE : List Bool := [true,true,true,true,true,false,true,true,true,false]
def cfg : Phase → Z0
  | .a r => ⟨0,leftA,[false,false,false]++r⟩
  | .e b n r => ⟨4,b::(List.replicate n true ++ leftE),r⟩

def next : Phase → Phase
  | .a r => .e (r.headD false) 0 r.tail
  | .e true n r => .e (r.headD false) (n+1) r.tail
  | .e false n r => .a (List.replicate n false ++ true::r)

def cost (v : Bool) : Phase → Nat
  | .a _ => 6
  | .e true _ _ => if v then 1 else 5
  | .e false n _ => 10+n

theorem fsweep (v : Bool) (n : Nat) (l r : List Bool) :
    run0 (table v) n ⟨5,List.replicate n true++l,r⟩ =
      some ⟨5,l,List.replicate n false++r⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table v) 1 ⟨5,true::(List.replicate n true++l),r⟩ =
      some ⟨5,List.replicate n true++l,false::r⟩ := by cases v <;> rfl
    have H := join0 h (ih (false::r))
    rw [show 1+n=n+1 by omega] at H
    have e : List.replicate n false ++ false::r = List.replicate (n+1) false ++ r := by
      change List.replicate n false ++ ([false]++r) = _
      rw [← List.append_assoc]
      exact congrArg (· ++ r) (List.replicate_append_replicate (n:=n) (m:=1) (a:=false))
    rw [e] at H
    simpa only [List.replicate_succ,List.cons_append] using H

theorem macroStep (v : Bool) (s : Phase) :
    run0 (table v) (cost v s) (cfg s) = some (cfg (next s)) := by
  cases s with
  | a r => cases v <;> cases r <;> rfl
  | e b n r =>
    cases b
    · have h1 : run0 (table v) 1 (cfg (.e false n r)) =
        some ⟨5,List.replicate n true++leftE,true::r⟩ := by cases v <;> rfl
      have h2 := fsweep v n leftE (true::r)
      have h3 : run0 (table v) 9 ⟨5,leftE,List.replicate n false++true::r⟩ =
          some (cfg (.a (List.replicate n false++true::r))) := by cases v <;> rfl
      have h := join0 (join0 h1 h2) h3
      rw [show 1+n+9=10+n by omega] at h
      exact h
    · cases v <;> cases n <;> cases r <;> rfl

def phases : Nat → Phase
  | 0 => .a [true]
  | n+1 => next (phases n)
theorem entry (v : Bool) : run0 (table v) 35 ⟨0,[],[]⟩ = some (cfg (phases 0)) := by cases v <;> rfl
theorem growth (v : Bool) (k : Nat) : run0 (table v) (cost v (phases k)) (cfg (phases k)) = some (cfg (phases (k+1))) :=
  macroStep v (phases k)
theorem positive (v : Bool) (s : Phase) : 0 < cost v s := by
  cases s with
  | a r => change 0 < 6; decide
  | e b n r => cases b <;> cases v <;> simp [cost] <;> omega
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun k => cfg (phases k)) 35 (fun k => cost v (phases k))
    (entry v) (fun k => positive v (phases k)) (growth v) m hm
#print axioms macroStep
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneLFR100_101
