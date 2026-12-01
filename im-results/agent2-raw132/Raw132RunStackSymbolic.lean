import Raw132RunStackGeneric
import Raw132LDRunBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2RunStackSymbolic
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent2RunStackGeneric
open BB6.Agent2Raw132LDRunBridge (bits Equiv equiv_run equiv_symm equiv_trans leftWord rightWord)

/-- A fixed bit prefix followed by an arbitrary suffix when `openTail` is true,
    and by the infinite blank tail otherwise. -/
structure Word where
  known : List Bool
  openTail : Bool
  deriving DecidableEq, Repr

def Word.denote (w : Word) (tail : List Bool) : List Bool :=
  w.known ++ (if w.openTail then tail else [])

def Word.pop (w : Word) : Option (Bool × Word) :=
  match w.known with
  | b::bs => some (b,⟨bs,w.openTail⟩)
  | [] => if w.openTail then none else some (false,w)

def Word.push (b : Bool) (w : Word) : Word := ⟨b::w.known,w.openTail⟩

theorem Word.push_sound (b : Bool) (w : Word) (t : List Bool) :
    (w.push b).denote t = b :: w.denote t := rfl

theorem Word.pop_sound {w w' : Word} {b : Bool} (h : w.pop = some (b,w')) (t : List Bool) :
    (w.denote t).headD false = b ∧ (w.denote t).tail = w'.denote t := by
  rcases w with ⟨k,o⟩
  cases k with
  | nil =>
    cases o <;> simp [Word.pop] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | cons a k =>
    simp [Word.pop] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

structure SymZ where
  q : Fin 6
  l : Word
  r : Word
  deriving DecidableEq, Repr

def SymZ.denote (z : SymZ) (lt rt : List Bool) : Z0 := ⟨z.q,z.l.denote lt,z.r.denote rt⟩

def symStep (table : PartialMachine) (z : SymZ) : Option SymZ :=
  match z.l.pop with
  | none => none
  | some (a,l) =>
    match (table (z.q,a)).bind id with
    | none => none
    | some mv => if mv.right then
        match z.r.pop with
        | none => none
        | some (b,r) => some ⟨mv.next,(l.push mv.write).push b,r⟩
      else some ⟨mv.next,l,z.r.push mv.write⟩

theorem symStep_sound (table : PartialMachine) {z z' : SymZ}
    (h : symStep table z = some z') (lt rt : List Bool) :
    step0 table (z.denote lt rt) = some (z'.denote lt rt) := by
  unfold symStep at h
  cases hl : z.l.pop with
  | none => simp [hl] at h
  | some al =>
    rcases al with ⟨a,l⟩
    obtain ⟨ha,hlt⟩ := Word.pop_sound hl lt
    simp only [hl] at h
    cases hm : (table (z.q,a)).bind id with
    | none => simp [hm] at h
    | some mv =>
      simp only [hm] at h
      cases hd : mv.right
      · simp [hd] at h
        subst z'
        unfold step0
        change (((table (z.q,(z.l.denote lt).headD false)).bind id).map
          (fun m => move0 m (z.denote lt rt))) = _
        rw [ha,hm]
        simp only [Option.map_some,move0,SymZ.denote,hd,Bool.false_eq_true,ite_false,hlt,Word.push_sound]
      · simp only [hd,ite_true] at h
        cases hr : z.r.pop with
        | none => simp [hr] at h
        | some br =>
          rcases br with ⟨b,r⟩
          obtain ⟨hb,hrt⟩ := Word.pop_sound hr rt
          simp [hr] at h
          subst z'
          unfold step0
          change (((table (z.q,(z.l.denote lt).headD false)).bind id).map
            (fun m => move0 m (z.denote lt rt))) = _
          rw [ha,hm]
          simp only [Option.map_some,move0,SymZ.denote,hd,ite_true,hlt,hb,hrt,Word.push_sound]

def symRun (table : PartialMachine) : Nat → SymZ → Option SymZ
  | 0,z => some z
  | n+1,z => (symStep table z).bind (symRun table n)

theorem symRun_sound (table : PartialMachine) (n : Nat) {z z' : SymZ}
    (h : symRun table n z = some z') (lt rt : List Bool) :
    run0 table n (z.denote lt rt) = some (z'.denote lt rt) := by
  induction n generalizing z with
  | zero =>
    have he := Option.some.inj h
    subst z'
    rfl
  | succ n ih =>
    cases hs : symStep table z with
    | none => simp [symRun,hs] at h
    | some w =>
      have hw : symRun table n w = some z' := by simpa [symRun,hs] using h
      simpa [run0,symStep_sound table hs lt rt] using ih hw

def Word.eqv (a b : Word) : Bool :=
  a.openTail == b.openTail && (if a.openTail then a.known == b.known else bits a.known == bits b.known)

theorem Word.eqv_sound {a b : Word} (h : a.eqv b = true) (t : List Bool) :
    bits (a.denote t) = bits (b.denote t) := by
  rcases a with ⟨ak,ao⟩
  rcases b with ⟨bk,bo⟩
  cases ao <;> cases bo <;> simp [Word.eqv] at h
  · simpa [Word.denote] using h
  · subst bk; rfl

def SymZ.eqv (a b : SymZ) : Bool := a.q == b.q && a.l.eqv b.l && a.r.eqv b.r

theorem SymZ.eqv_sound {a b : SymZ} (h : a.eqv b = true) (lt rt : List Bool) :
    Equiv (a.denote lt rt) (b.denote lt rt) := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  exact ⟨eq_of_beq h2.1,Word.eqv_sound h2.2 lt,Word.eqv_sound h1.2 rt⟩

def qOf (phase : Nat) : Fin 6 := ⟨phase/2%6,by omega⟩
def bOf (phase : Nat) : Bool := phase%2 == 1

def cfg (s : Stacks) : Z0 := ⟨qOf s.1, bOf s.1 :: leftWord s.2.1, rightWord s.2.2⟩

def input (s : Stacks) (p : Plan) : SymZ :=
  ⟨qOf s.1,
    ⟨bOf s.1 :: leftWord (s.2.1.take p.dl), decide (p.dl ≤ s.2.1.length)⟩,
    ⟨rightWord (s.2.2.take p.dr), decide (p.dr ≤ s.2.2.length)⟩⟩

def output (s : Stacks) (p : Plan) : SymZ :=
  ⟨qOf p.phase,
    ⟨bOf p.phase :: leftWord p.left, decide (p.dl ≤ s.2.1.length)⟩,
    ⟨rightWord p.right, decide (p.dr ≤ s.2.2.length)⟩⟩

def checkLocal (table : PartialMachine) (s : Stacks) (p : Plan) : Bool :=
  match symRun table p.steps (input s p) with
  | none => false
  | some z => z.eqv (output s p)

def checkLocalAll (table : PartialMachine) (C : Certificate) : Bool :=
  C.plans.all (fun e => checkLocal table e.1 e.2)

theorem leftWord_append (a b : List Nat) : leftWord (a++b) = leftWord a ++ leftWord b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [leftWord,ih,List.append_assoc]

theorem rightWord_append (a b : List Block) : rightWord (a++b) = rightWord a ++ rightWord b := by
  induction a with
  | nil => rfl
  | cons x a ih => rcases x with ⟨r,s⟩; simp [rightWord,ih,List.append_assoc]

theorem blank_tail (f : List α → List Bool) (h0 : f [] = []) (xs : List α) (d : Nat) :
    (if decide (d ≤ xs.length) then f (xs.drop d) else []) = f (xs.drop d) := by
  by_cases h : d ≤ xs.length
  · simp [h]
  · have he : xs.drop d = [] := List.drop_eq_nil_of_le (by omega)
    simp [he,h0]

theorem input_denote (s : Stacks) (p : Plan) :
    (input s p).denote (leftWord (s.2.1.drop p.dl)) (rightWord (s.2.2.drop p.dr)) = cfg s := by
  change Z0.mk (qOf s.1)
    (bOf s.1 :: (leftWord (s.2.1.take p.dl) ++
      (if decide (p.dl ≤ s.2.1.length) then leftWord (s.2.1.drop p.dl) else [])))
    (rightWord (s.2.2.take p.dr) ++
      (if decide (p.dr ≤ s.2.2.length) then rightWord (s.2.2.drop p.dr) else [])) = cfg s
  rw [blank_tail leftWord rfl, blank_tail rightWord rfl, ← leftWord_append, ← rightWord_append,
    List.take_append_drop,List.take_append_drop]
  rfl

theorem output_denote (s : Stacks) (p : Plan) :
    (output s p).denote (leftWord (s.2.1.drop p.dl)) (rightWord (s.2.2.drop p.dr)) = cfg (execute p s) := by
  change Z0.mk (qOf p.phase)
    (bOf p.phase :: (leftWord p.left ++
      (if decide (p.dl ≤ s.2.1.length) then leftWord (s.2.1.drop p.dl) else [])))
    (rightWord p.right ++
      (if decide (p.dr ≤ s.2.2.length) then rightWord (s.2.2.drop p.dr) else [])) = cfg (execute p s)
  rw [blank_tail leftWord rfl, blank_tail rightWord rfl, ← leftWord_append, ← rightWord_append]
  rfl

theorem input_context (C : Certificate) (s : Stacks) (p : Plan)
    (hl : p.dl ≤ C.ctxL) (hr : p.dr ≤ C.ctxR) : input (context C s) p = input s p := by
  simp [input,context,List.take_take,List.length_take,Nat.min_eq_left hl,Nat.min_eq_left hr,Nat.le_min,hl,hr]

theorem output_context (C : Certificate) (s : Stacks) (p : Plan)
    (hl : p.dl ≤ C.ctxL) (hr : p.dr ≤ C.ctxR) : output (context C s) p = output s p := by
  simp [output,context,List.length_take,Nat.le_min,hl,hr]

theorem local_sound (table : PartialMachine) (C : Certificate) (s : Stacks) (p : Plan)
    (hl : p.dl ≤ C.ctxL) (hr : p.dr ≤ C.ctxR)
    (h : checkLocal table (context C s) p = true) :
    ∃ z, run0 table p.steps (cfg s) = some z ∧ Equiv z (cfg (execute p s)) := by
  unfold checkLocal at h
  rw [input_context C s p hl hr,output_context C s p hl hr] at h
  cases hs : symRun table p.steps (input s p) with
  | none => simp [hs] at h
  | some z =>
    simp only [hs] at h
    let lt := leftWord (s.2.1.drop p.dl)
    let rt := rightWord (s.2.2.drop p.dr)
    have hrun := symRun_sound table p.steps hs lt rt
    have he := SymZ.eqv_sound h lt rt
    rw [input_denote s p] at hrun
    rw [output_denote s p] at he
    exact ⟨_,hrun,he⟩

theorem live (table : PartialMachine) (C : Certificate) (hc : check C = true)
    (hlocal : checkLocalAll table C = true) (k : Nat) :
    ∃ (t : Nat) (s : Stacks) (z : Z0), k ≤ t ∧ Good C s ∧
      run0 table t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg s) := by
  induction k with
  | zero => exact ⟨0,(0,[],[]),⟨0,[],[]⟩,by omega,good_start C hc,rfl,⟨rfl,rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨t,s,z,ht,hg,hr,he⟩ := ih
    obtain ⟨p,hp,⟨hl,hrp,hn⟩,hg'⟩ := good_step C hc s hg
    have hm := lookup_mem hp
    have hloc := List.all_eq_true.mp hlocal (context C s,p) hm
    obtain ⟨z',hr',he'⟩ := local_sound table C s p hl hrp hloc
    obtain ⟨w,hw,hew⟩ := equiv_run table p.steps (equiv_symm he) hr'
    exact ⟨t+p.steps,execute p s,w,by omega,hg',join0 hr hw,equiv_trans (equiv_symm hew) he'⟩

#print axioms symRun_sound
#print axioms live
end BB6.Agent2RunStackSymbolic
