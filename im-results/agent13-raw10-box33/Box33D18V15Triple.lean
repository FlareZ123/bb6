import Box33ExactMacro

namespace BB6.Agent13.Box33D18V15Triple
open C9Pair
open BB6.Agent13.Box33PrefixMacro BB6.Agent13.Box33ExactMacro
open BB6.Agent13.Box33D14Growth (z word)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace M14
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.F,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨5,.m1,[],[.d2]⟩
  | .m0,none,some .d0 => ⟨5,.m1,[],[.d2,.d0]⟩
  | .m0,none,some .d1 => ⟨5,.m1,[],[.d2,.d1]⟩
  | .m0,none,some .d2 => ⟨5,.m1,[],[.d2,.d2]⟩
  | .m0,none,some .d3 => ⟨5,.m1,[],[.d2,.d3]⟩
  | .m0,some .l0,none => ⟨5,.m1,[.l0],[.d2]⟩
  | .m0,some .l0,some .d0 => ⟨5,.m1,[.l0],[.d2,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨5,.m1,[.l0],[.d2,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨5,.m1,[.l0],[.d2,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨5,.m1,[.l0],[.d2,.d3]⟩
  | .m1,none,none => ⟨10,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨10,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨12,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨10,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨7,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨5,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨6,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨6,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨5,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨6,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨5,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => none
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .F true c)
  | .F,false => some (left .F false c)
  | .F,true => some (right .A true c)
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,0,11,20,1,13,18,13,15,24,21,4]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M14

namespace M20
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.F,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨5,.m1,[],[.d2]⟩
  | .m0,none,some .d0 => ⟨5,.m1,[],[.d2,.d0]⟩
  | .m0,none,some .d1 => ⟨5,.m1,[],[.d2,.d1]⟩
  | .m0,none,some .d2 => ⟨5,.m1,[],[.d2,.d2]⟩
  | .m0,none,some .d3 => ⟨5,.m1,[],[.d2,.d3]⟩
  | .m0,some .l0,none => ⟨5,.m1,[.l0],[.d2]⟩
  | .m0,some .l0,some .d0 => ⟨5,.m1,[.l0],[.d2,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨5,.m1,[.l0],[.d2,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨5,.m1,[.l0],[.d2,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨5,.m1,[.l0],[.d2,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => none
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .F true c)
  | .F,false => some (right .B true c)
  | .F,true => some (right .A true c)
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,0,11,20,1,13,18,13,15,24,8,4]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M20

namespace M35
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.E,false,[],[]⟩
  | .m2 => ⟨.E,true,[],[]⟩
  | .m3 => ⟨.D,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨2,.m1,[.l0],[]⟩
  | .m0,none,some .d0 => ⟨2,.m1,[.l0],[.d0]⟩
  | .m0,none,some .d1 => ⟨2,.m1,[.l0],[.d1]⟩
  | .m0,none,some .d2 => ⟨2,.m1,[.l0],[.d2]⟩
  | .m0,none,some .d3 => ⟨2,.m1,[.l0],[.d3]⟩
  | .m0,some .l0,none => ⟨2,.m1,[.l0,.l0],[]⟩
  | .m0,some .l0,some .d0 => ⟨2,.m1,[.l0,.l0],[.d0]⟩
  | .m0,some .l0,some .d1 => ⟨2,.m1,[.l0,.l0],[.d1]⟩
  | .m0,some .l0,some .d2 => ⟨2,.m1,[.l0,.l0],[.d2]⟩
  | .m0,some .l0,some .d3 => ⟨2,.m1,[.l0,.l0],[.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨5,.m1,[.l0],[]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m3,[],[.d2]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m3,[],[.d2,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m3,[],[.d2,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m3,[],[.d2,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m3,[],[.d2,.d3]⟩
  | .m2,none,none => ⟨4,.m3,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨4,.m3,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨3,.m1,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨4,.m3,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨3,.m2,[.l0],[]⟩
  | .m2,some .l0,none => ⟨4,.m3,[.l0],[.d1]⟩
  | .m2,some .l0,some .d0 => ⟨4,.m3,[.l0],[.d1]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[.l0,.l0],[]⟩
  | .m2,some .l0,some .d2 => ⟨4,.m3,[.l0],[.d3]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,none,none => ⟨2,.m1,[],[]⟩
  | .m3,none,some .d0 => ⟨2,.m1,[],[.d0]⟩
  | .m3,none,some .d1 => ⟨2,.m1,[],[.d1]⟩
  | .m3,none,some .d2 => ⟨2,.m1,[],[.d2]⟩
  | .m3,none,some .d3 => ⟨2,.m1,[],[.d3]⟩
  | .m3,some .l0,none => ⟨3,.m3,[],[]⟩
  | .m3,some .l0,some .d0 => ⟨3,.m3,[],[.d0,.d0]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m3,[],[.d0,.d1]⟩
  | .m3,some .l0,some .d2 => ⟨3,.m3,[],[.d0,.d2]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[],[.d0,.d3]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (right .E true c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,20,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M35

namespace M36
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.E,false,[],[]⟩
  | .m2 => ⟨.E,true,[],[]⟩
  | .m3 => ⟨.D,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨2,.m1,[.l0],[]⟩
  | .m0,none,some .d0 => ⟨2,.m1,[.l0],[.d0]⟩
  | .m0,none,some .d1 => ⟨25,.m0,[.l0],[]⟩
  | .m0,none,some .d2 => ⟨2,.m1,[.l0],[.d2]⟩
  | .m0,none,some .d3 => ⟨2,.m1,[.l0],[.d3]⟩
  | .m0,some .l0,none => ⟨2,.m1,[.l0,.l0],[]⟩
  | .m0,some .l0,some .d0 => ⟨2,.m1,[.l0,.l0],[.d0]⟩
  | .m0,some .l0,some .d1 => ⟨2,.m1,[.l0,.l0],[.d1]⟩
  | .m0,some .l0,some .d2 => ⟨2,.m1,[.l0,.l0],[.d2]⟩
  | .m0,some .l0,some .d3 => ⟨2,.m1,[.l0,.l0],[.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨7,.m1,[.l0],[]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m3,[],[.d2]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m3,[],[.d2,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m3,[],[.d2,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m3,[],[.d2,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m3,[],[.d2,.d3]⟩
  | .m2,none,none => ⟨4,.m3,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨4,.m3,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m1,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨4,.m3,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨5,.m2,[.l0],[]⟩
  | .m2,some .l0,none => ⟨4,.m3,[.l0],[.d1]⟩
  | .m2,some .l0,some .d0 => ⟨4,.m3,[.l0],[.d1]⟩
  | .m2,some .l0,some .d1 => ⟨5,.m1,[.l0,.l0],[]⟩
  | .m2,some .l0,some .d2 => ⟨4,.m3,[.l0],[.d3]⟩
  | .m2,some .l0,some .d3 => ⟨5,.m2,[.l0,.l0],[]⟩
  | .m3,none,none => ⟨2,.m1,[],[]⟩
  | .m3,none,some .d0 => ⟨2,.m1,[],[.d0]⟩
  | .m3,none,some .d1 => ⟨2,.m1,[],[.d1]⟩
  | .m3,none,some .d2 => ⟨2,.m1,[],[.d2]⟩
  | .m3,none,some .d3 => ⟨2,.m1,[],[.d3]⟩
  | .m3,some .l0,none => ⟨3,.m3,[],[]⟩
  | .m3,some .l0,some .d0 => ⟨3,.m3,[],[.d0,.d0]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m3,[],[.d0,.d1]⟩
  | .m3,some .l0,some .d2 => ⟨3,.m3,[],[.d0,.d2]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[],[.d0,.d3]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (left .A false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (right .E true c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,1,1,13,18,13,15,4,20,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M36

namespace M39
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨7,.m1,[],[.d2]⟩
  | .m0,none,some .d0 => ⟨7,.m1,[],[.d2,.d0]⟩
  | .m0,none,some .d1 => ⟨7,.m1,[],[.d2,.d1]⟩
  | .m0,none,some .d2 => ⟨7,.m1,[],[.d2,.d2]⟩
  | .m0,none,some .d3 => ⟨7,.m1,[],[.d2,.d3]⟩
  | .m0,some .l0,none => ⟨7,.m1,[.l0],[.d2]⟩
  | .m0,some .l0,some .d0 => ⟨7,.m1,[.l0],[.d2,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨7,.m1,[.l0],[.d2,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨7,.m1,[.l0],[.d2,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨7,.m1,[.l0],[.d2,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .E false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,17,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M39

namespace M41
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨3,.m1,[],[.d1]⟩
  | .m0,none,some .d0 => ⟨3,.m1,[],[.d1,.d0]⟩
  | .m0,none,some .d1 => ⟨3,.m1,[],[.d1,.d1]⟩
  | .m0,none,some .d2 => ⟨3,.m1,[],[.d1,.d2]⟩
  | .m0,none,some .d3 => ⟨3,.m1,[],[.d1,.d3]⟩
  | .m0,some .l0,none => ⟨3,.m1,[.l0],[.d1]⟩
  | .m0,some .l0,some .d0 => ⟨3,.m1,[.l0],[.d1,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨3,.m1,[.l0],[.d1,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨3,.m1,[.l0],[.d1,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨3,.m1,[.l0],[.d1,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .D true c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,15,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M41

namespace M43
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨3,.m1,[],[]⟩
  | .m0,none,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m0,none,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m0,none,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m0,none,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m0,some .l0,none => ⟨3,.m1,[.l0],[]⟩
  | .m0,some .l0,some .d0 => ⟨3,.m1,[.l0],[.d0,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨3,.m1,[.l0],[.d0,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨3,.m1,[.l0],[.d0,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨3,.m1,[.l0],[.d0,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .D false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,13,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M43

namespace M44
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨3,.m1,[],[.d1]⟩
  | .m0,none,some .d0 => ⟨3,.m1,[],[.d1,.d0]⟩
  | .m0,none,some .d1 => ⟨3,.m1,[],[.d1,.d1]⟩
  | .m0,none,some .d2 => ⟨3,.m1,[],[.d1,.d2]⟩
  | .m0,none,some .d3 => ⟨3,.m1,[],[.d1,.d3]⟩
  | .m0,some .l0,none => ⟨3,.m1,[.l0],[.d1]⟩
  | .m0,some .l0,some .d0 => ⟨3,.m1,[.l0],[.d1,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨3,.m1,[.l0],[.d1,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨3,.m1,[.l0],[.d1,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨3,.m1,[.l0],[.d1,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .C true c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,11,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M44

namespace M45
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨7,.m1,[],[.d2]⟩
  | .m0,none,some .d0 => ⟨7,.m1,[],[.d2,.d0]⟩
  | .m0,none,some .d1 => ⟨7,.m1,[],[.d2,.d1]⟩
  | .m0,none,some .d2 => ⟨7,.m1,[],[.d2,.d2]⟩
  | .m0,none,some .d3 => ⟨7,.m1,[],[.d2,.d3]⟩
  | .m0,some .l0,none => ⟨7,.m1,[.l0],[.d2]⟩
  | .m0,some .l0,some .d0 => ⟨7,.m1,[.l0],[.d2,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨7,.m1,[.l0],[.d2,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨7,.m1,[.l0],[.d2,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨7,.m1,[.l0],[.d2,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (right .C false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,10,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M45

namespace M46
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨3,.m1,[],[]⟩
  | .m0,none,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m0,none,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m0,none,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m0,none,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m0,some .l0,none => ⟨3,.m1,[.l0],[]⟩
  | .m0,some .l0,some .d0 => ⟨3,.m1,[.l0],[.d0,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨3,.m1,[.l0],[.d0,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨3,.m1,[.l0],[.d0,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨3,.m1,[.l0],[.d0,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .C false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,9,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M46

namespace M47
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨5,.m1,[],[.d2]⟩
  | .m0,none,some .d0 => ⟨5,.m1,[],[.d2,.d0]⟩
  | .m0,none,some .d1 => ⟨5,.m1,[],[.d2,.d1]⟩
  | .m0,none,some .d2 => ⟨5,.m1,[],[.d2,.d2]⟩
  | .m0,none,some .d3 => ⟨5,.m1,[],[.d2,.d3]⟩
  | .m0,some .l0,none => ⟨5,.m1,[.l0],[.d2]⟩
  | .m0,some .l0,some .d0 => ⟨5,.m1,[.l0],[.d2,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨5,.m1,[.l0],[.d2,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨5,.m1,[.l0],[.d2,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨5,.m1,[.l0],[.d2,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (right .B true c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,8,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M47

namespace M48
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨5,.m1,[],[.d1]⟩
  | .m0,none,some .d0 => ⟨5,.m1,[],[.d1,.d0]⟩
  | .m0,none,some .d1 => ⟨5,.m1,[],[.d1,.d1]⟩
  | .m0,none,some .d2 => ⟨5,.m1,[],[.d1,.d2]⟩
  | .m0,none,some .d3 => ⟨5,.m1,[],[.d1,.d3]⟩
  | .m0,some .l0,none => ⟨5,.m1,[.l0],[.d1]⟩
  | .m0,some .l0,some .d0 => ⟨5,.m1,[.l0],[.d1,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨5,.m1,[.l0],[.d1,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨5,.m1,[.l0],[.d1,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨5,.m1,[.l0],[.d1,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .B false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,24,11,20,1,13,18,13,15,4,5,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M48

namespace M54
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨7,.m1,[],[.d3]⟩
  | .m0,none,some .d0 => ⟨7,.m1,[],[.d3,.d0]⟩
  | .m0,none,some .d1 => ⟨7,.m1,[],[.d3,.d1]⟩
  | .m0,none,some .d2 => ⟨7,.m1,[],[.d3,.d2]⟩
  | .m0,none,some .d3 => ⟨7,.m1,[],[.d3,.d3]⟩
  | .m0,some .l0,none => ⟨7,.m1,[.l0],[.d3]⟩
  | .m0,some .l0,some .d0 => ⟨7,.m1,[.l0],[.d3,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨7,.m1,[.l0],[.d3,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨7,.m1,[.l0],[.d3,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨7,.m1,[.l0],[.d3,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F false c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (right .B false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,22,11,20,1,13,18,13,15,4,6,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M54

namespace M56
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.E,false,[],[]⟩
  | .m2 => ⟨.E,true,[],[]⟩
  | .m3 => ⟨.D,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨4,.m1,[.l0],[]⟩
  | .m0,none,some .d0 => ⟨4,.m1,[.l0],[.d0]⟩
  | .m0,none,some .d1 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m0,none,some .d2 => ⟨4,.m1,[.l0],[.d2]⟩
  | .m0,none,some .d3 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m0,some .l0,none => ⟨4,.m1,[.l0,.l0],[]⟩
  | .m0,some .l0,some .d0 => ⟨4,.m1,[.l0,.l0],[.d0]⟩
  | .m0,some .l0,some .d1 => ⟨4,.m1,[.l0,.l0],[.d1]⟩
  | .m0,some .l0,some .d2 => ⟨4,.m1,[.l0,.l0],[.d2]⟩
  | .m0,some .l0,some .d3 => ⟨4,.m1,[.l0,.l0],[.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨5,.m1,[.l0],[]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m3,[],[.d2]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m3,[],[.d2,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m3,[],[.d2,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m3,[],[.d2,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m3,[],[.d2,.d3]⟩
  | .m2,none,none => ⟨4,.m3,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨4,.m3,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨3,.m1,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨4,.m3,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨3,.m2,[.l0],[]⟩
  | .m2,some .l0,none => ⟨4,.m3,[.l0],[.d1]⟩
  | .m2,some .l0,some .d0 => ⟨4,.m3,[.l0],[.d1]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[.l0,.l0],[]⟩
  | .m2,some .l0,some .d2 => ⟨4,.m3,[.l0],[.d3]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,none,none => ⟨2,.m1,[],[]⟩
  | .m3,none,some .d0 => ⟨2,.m1,[],[.d0]⟩
  | .m3,none,some .d1 => ⟨2,.m1,[],[.d1]⟩
  | .m3,none,some .d2 => ⟨2,.m1,[],[.d2]⟩
  | .m3,none,some .d3 => ⟨2,.m1,[],[.d3]⟩
  | .m3,some .l0,none => ⟨3,.m3,[],[]⟩
  | .m3,some .l0,some .d0 => ⟨3,.m3,[],[.d0,.d0]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m3,[],[.d0,.d1]⟩
  | .m3,some .l0,some .d2 => ⟨3,.m3,[],[.d0,.d2]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[],[.d0,.d3]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F false c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .A true c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,22,11,20,1,13,18,13,15,4,3,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M56

namespace M57
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,true,[true],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨5,.m1,[],[.d1]⟩
  | .m0,none,some .d0 => ⟨5,.m1,[],[.d1,.d0]⟩
  | .m0,none,some .d1 => ⟨5,.m1,[],[.d1,.d1]⟩
  | .m0,none,some .d2 => ⟨5,.m1,[],[.d1,.d2]⟩
  | .m0,none,some .d3 => ⟨5,.m1,[],[.d1,.d3]⟩
  | .m0,some .l0,none => ⟨5,.m1,[.l0],[.d1]⟩
  | .m0,some .l0,some .d0 => ⟨5,.m1,[.l0],[.d1,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨5,.m1,[.l0],[.d1,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨5,.m1,[.l0],[.d1,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨5,.m1,[.l0],[.d1,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F false c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .A false c)
  | .F,true => none
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,22,11,20,1,13,18,13,15,4,1,0]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 7
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M57

namespace M58
inductive Mode where
  | m0 | m1 | m2 | m3
inductive L where
  | l0
inductive D where
  | d0 | d1 | d2 | d3
def shape : Mode → Shape
  | .m0 => ⟨.A,false,[false],[false,false]⟩
  | .m1 => ⟨.D,true,[],[]⟩
  | .m2 => ⟨.E,false,[],[]⟩
  | .m3 => ⟨.E,true,[],[]⟩
def leftWord : L → List Bool
  | .l0 => [true,true,true]
def rightWord : D → List Bool
  | .d0 => [false,false,false]
  | .d1 => [false,true,false]
  | .d2 => [false,false,true]
  | .d3 => [false,true,true]
def rule : Mode → Option L → Option D → Rule Mode L D
  | .m0,none,none => ⟨13,.m1,[],[.d1]⟩
  | .m0,none,some .d0 => ⟨13,.m1,[],[.d1,.d0]⟩
  | .m0,none,some .d1 => ⟨13,.m1,[],[.d1,.d1]⟩
  | .m0,none,some .d2 => ⟨13,.m1,[],[.d1,.d2]⟩
  | .m0,none,some .d3 => ⟨13,.m1,[],[.d1,.d3]⟩
  | .m0,some .l0,none => ⟨13,.m1,[.l0],[.d1]⟩
  | .m0,some .l0,some .d0 => ⟨13,.m1,[.l0],[.d1,.d0]⟩
  | .m0,some .l0,some .d1 => ⟨13,.m1,[.l0],[.d1,.d1]⟩
  | .m0,some .l0,some .d2 => ⟨13,.m1,[.l0],[.d1,.d2]⟩
  | .m0,some .l0,some .d3 => ⟨13,.m1,[.l0],[.d1,.d3]⟩
  | .m1,none,none => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d0 => ⟨8,.m1,[],[.d1]⟩
  | .m1,none,some .d1 => ⟨10,.m1,[],[.d2]⟩
  | .m1,none,some .d2 => ⟨8,.m1,[],[.d3]⟩
  | .m1,none,some .d3 => ⟨2,.m2,[],[.d3]⟩
  | .m1,some .l0,none => ⟨3,.m1,[],[]⟩
  | .m1,some .l0,some .d0 => ⟨3,.m1,[],[.d0,.d0]⟩
  | .m1,some .l0,some .d1 => ⟨3,.m1,[],[.d0,.d1]⟩
  | .m1,some .l0,some .d2 => ⟨3,.m1,[],[.d0,.d2]⟩
  | .m1,some .l0,some .d3 => ⟨3,.m1,[],[.d0,.d3]⟩
  | .m2,none,none => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d0 => ⟨6,.m1,[],[.d1]⟩
  | .m2,none,some .d1 => ⟨5,.m2,[.l0],[]⟩
  | .m2,none,some .d2 => ⟨6,.m1,[],[.d3]⟩
  | .m2,none,some .d3 => ⟨2,.m3,[],[.d3]⟩
  | .m2,some .l0,none => ⟨3,.m1,[],[.d2]⟩
  | .m2,some .l0,some .d0 => ⟨3,.m1,[],[.d2,.d0]⟩
  | .m2,some .l0,some .d1 => ⟨3,.m1,[],[.d2,.d1]⟩
  | .m2,some .l0,some .d2 => ⟨3,.m1,[],[.d2,.d2]⟩
  | .m2,some .l0,some .d3 => ⟨3,.m1,[],[.d2,.d3]⟩
  | .m3,none,none => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d0 => ⟨4,.m1,[],[.d1]⟩
  | .m3,none,some .d1 => ⟨3,.m2,[.l0],[]⟩
  | .m3,none,some .d2 => ⟨4,.m1,[],[.d3]⟩
  | .m3,none,some .d3 => ⟨3,.m3,[.l0],[]⟩
  | .m3,some .l0,none => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d0 => ⟨4,.m1,[.l0],[.d1]⟩
  | .m3,some .l0,some .d1 => ⟨3,.m2,[.l0,.l0],[]⟩
  | .m3,some .l0,some .d2 => ⟨4,.m1,[.l0],[.d3]⟩
  | .m3,some .l0,some .d3 => ⟨3,.m3,[.l0,.l0],[]⟩
def spec : ExactSpec Mode L D := ⟨shape,leftWord,rightWord,word [] z,word [] z,.m0,rule⟩
def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (left .F false c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (left .D true c)
  | .E,true => some (right .A true c)
  | .F,false => none
  | .F,true => some (left .A true c)
theorem positive : ExactPositive spec := by
  intro m a d
  cases a with
  | none =>
    cases d with
    | none => cases m <;> decide
    | some d => cases m <;> cases d <;> decide
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> decide
    | some d => cases m <;> cases a <;> cases d <;> decide

theorem sound : ExactSound spec step := by
  intro m a d l r
  cases a with
  | none =>
    cases d with
    | none => cases m <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
  | some a =>
    cases d with
    | none => cases m <;> cases a <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]
    | some d => cases m <;> cases a <;> cases d <;> simp [spec,shape,leftWord,rightWord,rule,atShape,inStack,outStack,blocks,Box33PrefixMacro.run,step,left,right,word]

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,21,11,20,1,13,18,13,15,4,0,3]
def table : Machine := fun s => decode (codes.getD (index s).val 0)

theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map project = step (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl

theorem never : NeverHalts table := by
  apply sourceNever table step project_step
  intro n
  let k : Nat := 0
  have hi : Box33PrefixMacro.run step k (project BB6Coverage.blank) =
      some (exactPhase spec spec.initial [] []) := by
    simp [k,project,Box33Source.project,BB6Coverage.blank,Box33Source.q,Box33Source.perm,exactPhase,spec,shape,atShape,blocks,leftWord,rightWord,word,Box33PrefixMacro.run,step,left,right]
  intro h
  have hc := exactNever spec step sound positive (n-k) spec.initial [] []
  by_cases hn : n≤k
  · rw [←show n+(k-n)=k by omega,Box33PrefixMacro.run_add,h] at hi
    contradiction
  · rw [←show k+(n-k)=n by omega,Box33PrefixMacro.run_add,hi,Option.bind_some] at h
    exact hc h

def partialTable : PartialMachine := fun s => some (table s)
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  exact never

#print axioms compatible_never
end M58
end BB6.Agent13.Box33D18V15Triple
