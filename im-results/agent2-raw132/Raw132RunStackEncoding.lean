import Raw132RunStackFast
import Raw132RunStackSymbolic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2RunStackEncoding
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent2RunStackGeneric (Block Stacks Plan)
open BB6.Agent2RunStackFast
open BB6.Agent2RunStackSymbolic (Word SymZ symRun symRun_sound qOf bOf)
open BB6.Agent2Raw132LDRunBridge (bits Equiv equiv_run equiv_symm equiv_trans)

/-- Arbitrary finite words for the two stack alphabets. Neither injectivity nor
    unique parsing is needed: the local symbolic tape proof checks each plan. -/
structure Encoding where
  left : Nat → List Bool
  right : Block → List Bool

def wordL (E : Encoding) (xs : List Nat) : List Bool := xs.flatMap E.left

def wordR (E : Encoding) (xs : List Block) : List Bool := xs.flatMap E.right

/-- Ordinary left runs below 1000 end in zero; codes 999+k for k≥1 are
    pure-one chunks. Right blocks may have zero in either component. -/
def chunkEncoding : Encoding where
  left k := if k < 1000 then List.replicate k true ++ [false] else List.replicate (k-999) true
  right b := List.replicate b.1 false ++ List.replicate b.2 true

def cfg (E : Encoding) (s : Stacks) : Z0 := ⟨qOf s.1, bOf s.1 :: (wordL E) s.2.1, (wordR E) s.2.2⟩

def input (E : Encoding) (s : Stacks) (p : Plan) : SymZ :=
  ⟨qOf s.1,
    ⟨bOf s.1 :: (wordL E) (s.2.1.take p.dl), decide (p.dl ≤ s.2.1.length)⟩,
    ⟨(wordR E) (s.2.2.take p.dr), decide (p.dr ≤ s.2.2.length)⟩⟩

def output (E : Encoding) (s : Stacks) (p : Plan) : SymZ :=
  ⟨qOf p.phase,
    ⟨bOf p.phase :: (wordL E) p.left, decide (p.dl ≤ s.2.1.length)⟩,
    ⟨(wordR E) p.right, decide (p.dr ≤ s.2.2.length)⟩⟩

def checkLocal (E : Encoding) (table : PartialMachine) (s : Stacks) (p : Plan) : Bool :=
  match symRun table p.steps (input E s p) with
  | none => false
  | some z => z.eqv (output E s p)

def checkLocalAll (E : Encoding) (table : PartialMachine) (C : Certificate) : Bool :=
  C.plans.all (fun s p => checkLocal E table s p)

theorem wordL_append (E : Encoding) (a b : List Nat) : wordL E (a++b) = wordL E a ++ wordL E b := by
  simp [wordL,List.flatMap_append]

theorem wordR_append (E : Encoding) (a b : List Block) : wordR E (a++b) = wordR E a ++ wordR E b := by
  simp [wordR,List.flatMap_append]

theorem blank_tail (f : List α → List Bool) (h0 : f [] = []) (xs : List α) (d : Nat) :
    (if decide (d ≤ xs.length) then f (xs.drop d) else []) = f (xs.drop d) := by
  by_cases h : d ≤ xs.length
  · simp [h]
  · have he : xs.drop d = [] := List.drop_eq_nil_of_le (by omega)
    simp [he,h0]

theorem input_denote (E : Encoding) (s : Stacks) (p : Plan) :
    (input E s p).denote ((wordL E) (s.2.1.drop p.dl)) ((wordR E) (s.2.2.drop p.dr)) = cfg E s := by
  change Z0.mk (qOf s.1)
    (bOf s.1 :: ((wordL E) (s.2.1.take p.dl) ++
      (if decide (p.dl ≤ s.2.1.length) then (wordL E) (s.2.1.drop p.dl) else [])))
    ((wordR E) (s.2.2.take p.dr) ++
      (if decide (p.dr ≤ s.2.2.length) then (wordR E) (s.2.2.drop p.dr) else [])) = cfg E s
  rw [blank_tail (wordL E) rfl, blank_tail (wordR E) rfl, ← wordL_append, ← wordR_append,
    List.take_append_drop,List.take_append_drop]
  rfl

theorem output_denote (E : Encoding) (s : Stacks) (p : Plan) :
    (output E s p).denote ((wordL E) (s.2.1.drop p.dl)) ((wordR E) (s.2.2.drop p.dr)) = cfg E (execute p s) := by
  change Z0.mk (qOf p.phase)
    (bOf p.phase :: ((wordL E) p.left ++
      (if decide (p.dl ≤ s.2.1.length) then (wordL E) (s.2.1.drop p.dl) else [])))
    ((wordR E) p.right ++
      (if decide (p.dr ≤ s.2.2.length) then (wordR E) (s.2.2.drop p.dr) else [])) = cfg E (execute p s)
  rw [blank_tail (wordL E) rfl, blank_tail (wordR E) rfl, ← wordL_append, ← wordR_append]
  rfl

theorem input_context (E : Encoding) (C : Certificate) (s : Stacks) (p : Plan)
    (hl : p.dl ≤ C.ctxL) (hr : p.dr ≤ C.ctxR) : input E (context C s) p = input E s p := by
  simp [input,context,List.take_take,List.length_take,Nat.min_eq_left hl,Nat.min_eq_left hr,Nat.le_min,hl,hr]

theorem output_context (E : Encoding) (C : Certificate) (s : Stacks) (p : Plan)
    (hl : p.dl ≤ C.ctxL) (hr : p.dr ≤ C.ctxR) : output E (context C s) p = output E s p := by
  simp [output,context,List.length_take,Nat.le_min,hl,hr]

theorem local_sound (E : Encoding) (table : PartialMachine) (C : Certificate) (s : Stacks) (p : Plan)
    (hl : p.dl ≤ C.ctxL) (hr : p.dr ≤ C.ctxR)
    (h : checkLocal E table (context C s) p = true) :
    ∃ z, run0 table p.steps (cfg E s) = some z ∧ Equiv z (cfg E (execute p s)) := by
  unfold checkLocal at h
  rw [input_context E C s p hl hr,output_context E C s p hl hr] at h
  cases hs : symRun table p.steps (input E s p) with
  | none => simp [hs] at h
  | some z =>
    simp only [hs] at h
    let lt := (wordL E) (s.2.1.drop p.dl)
    let rt := (wordR E) (s.2.2.drop p.dr)
    have hrun := symRun_sound table p.steps hs lt rt
    have he := SymZ.eqv_sound h lt rt
    rw [input_denote E s p] at hrun
    rw [output_denote E s p] at he
    exact ⟨_,hrun,he⟩

theorem live (E : Encoding) (table : PartialMachine) (C : Certificate) (hc : check C = true)
    (hlocal : checkLocalAll E table C = true) (k : Nat) :
    ∃ (t : Nat) (s : Stacks) (z : Z0), k ≤ t ∧ Good C s ∧
      run0 table t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg E s) := by
  induction k with
  | zero => exact ⟨0,(0,[],[]),⟨0,[],[]⟩,by omega,good_start C hc,rfl,⟨rfl,rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨t,s,z,ht,hg,hr,he⟩ := ih
    obtain ⟨p,hp,⟨hl,hrp,hn⟩,hg'⟩ := good_step C hc s hg
    have hloc := C.plans.all_find _ hlocal hp
    obtain ⟨z',hr',he'⟩ := local_sound E table C s p hl hrp hloc
    obtain ⟨w,hw,hew⟩ := equiv_run table p.steps (equiv_symm he) hr'
    exact ⟨t+p.steps,execute p s,w,by omega,hg',join0 hr hw,equiv_trans (equiv_symm hew) he'⟩

#print axioms live
end BB6.Agent2RunStackEncoding
