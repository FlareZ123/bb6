import H023

namespace H023.Frontier

/-- Replace only the left suffix at depth `n` (0-based).
    The cell at left index `n` is the first potentially different cell. -/
def patch (l : Stream) (n : Nat) (tail : Stream) : Stream :=
  fun i => if i < n then l i else tail (i - n)

def cfgPatch (c : Cfg) (n : Nat) (tail : Stream) : Cfg :=
  ⟨c.q,patch c.l n tail,c.a,c.r⟩

@[simp] theorem patch_zero (l tail : Stream) : patch l 0 tail = tail := by
  funext i
  simp [patch]

@[simp] theorem hd_patch_succ (l tail : Stream) (n : Nat) :
    hd (patch l (n+1) tail) = hd l := by
  simp [hd,patch]

theorem tl_patch_succ (l tail : Stream) (n : Nat) :
    tl (patch l (n+1) tail) = patch (tl l) n tail := by
  funext i
  simp only [tl,patch]
  have h : i+1 < n+1 ↔ i<n := by omega
  have he : i+1-(n+1)=i-n := by omega
  simp [h,he]

theorem cons_patch (b : Bool) (l tail : Stream) (n : Nat) :
    cons b (patch l n tail) = patch (cons b l) (n+1) tail := by
  funext i
  cases i with
  | zero => simp [cons,patch]
  | succ i =>
    simp only [cons,patch]
    have h : i+1 < n+1 ↔ i<n := by omega
    have he : i+1-(n+1)=i-n := by omega
    simp [h,he]

@[simp] theorem cons_patch_zero (b : Bool) (l tail : Stream) :
    cons b tail = patch (cons b l) 1 tail := by
  simpa only [patch_zero] using cons_patch b l tail 0

/-- Every successful primitive move has the indicated direction. -/
def leftward (c : Cfg) : Bool :=
  match c.q,c.a with
  | .A,_ | .B,false | .C,_ | .E,false | .F,true => true
  | _,_ => false

def canMove (c : Cfg) (n : Nat) : Prop :=
  leftward c = false ∨ 0 < n

def nextDepth (c : Cfg) (n : Nat) : Nat :=
  if leftward c then n-1 else n+1

theorem step_patch (c : Cfg) (n : Nat) (tail : Stream)
    (h : canMove c n) :
    step (cfgPatch c n tail) =
      (step c).map (fun c' => cfgPatch c' (nextDepth c n) tail) := by
  rcases c with ⟨q,l,a,r⟩
  cases q <;> cases a <;> cases n <;>
    simp_all [canMove,leftward,nextDepth,cfgPatch,step,left,right,
      tl_patch_succ,cons_patch]
  all_goals exact cons_patch_zero _ _ _

/-- A trace that never reads the patched suffix. Its last position is
    immediately to the right of that suffix when `n' = 0`. -/
inductive SafePath : Cfg → Nat → Nat → Cfg → Nat → Prop
  | nil (c : Cfg) (n : Nat) : SafePath c n 0 c n
  | cons {c c₁ c₂ : Cfg} {n t n₂ : Nat}
      (ok : canMove c n) (hs : step c = some c₁)
      (rest : SafePath c₁ (nextDepth c n) t c₂ n₂) :
      SafePath c n (t+1) c₂ n₂

theorem SafePath.run_patch {c c' : Cfg} {n t n' : Nat}
    (h : SafePath c n t c' n') (tail : Stream) :
    run t (cfgPatch c n tail) = some (cfgPatch c' n' tail) := by
  induction h with
  | nil => rfl
  | cons ok hs rest ih =>
    simp only [run,step_patch _ _ _ ok,hs,Option.map_some,Option.bind_some,ih]

/-- Arrival in B is necessarily a left move (A0 or F1).
    If this is the first access to the patched suffix and its head is 1,
    the very next query fails. -/
theorem contact_B (c : Cfg) (tail : Stream)
    (h : (step c).map Cfg.q = some .B) (ht : hd tail = true) :
    ∃ c', step (cfgPatch c 0 tail) = some c' ∧
      c'.q = .B ∧ c'.a = true ∧ step c' = none := by
  rcases c with ⟨q,l,a,r⟩
  cases q <;> cases a <;> simp_all [step,left,right,cfgPatch]
  all_goals exact ⟨⟨.B,tl tail,true,cons true r⟩,by simp [ht],rfl,rfl,rfl⟩

/-- Exact first failed query after an arbitrarily long successful
    prefix that has not touched the modified suffix. -/
theorem halt_at_first_contact_B {c c' : Cfg} {n t : Nat}
    (path : SafePath c n t c' 0)
    (h : (step c').map Cfg.q = some .B)
    (tail : Stream) (ht : hd tail = true) :
    (∃ hcfg, run (t+1) (cfgPatch c n tail) = some hcfg ∧
      hcfg.q = .B ∧ hcfg.a = true) ∧
      run (t+2) (cfgPatch c n tail) = none := by
  obtain ⟨hc,hs,hq,ha,hh⟩ := contact_B c' tail h ht
  have h1 := path.run_patch tail
  have hr : run (t+1) (cfgPatch c n tail) = some hc := by
    rw [run_add,h1]
    simp [run,hs]
  refine ⟨⟨hc,hr,hq,ha⟩,?_⟩
  rw [show t+2=(t+1)+1 by omega,run_add,hr]
  simp [run,hh]

theorem patch_blank (n : Nat) (tail : Stream) :
    patch zero n tail = rep false n tail := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←zero_cons]
    rw [←cons_patch false zero tail n,ih,rep_succ]

def S : Cfg := D zero false (cons true (cons false (rep true 8 zero)))
def gate (b k : Nat) : Cfg :=
  E (rep false (b+5) (pair false true (k+1) zero)) (rep true 6 zero)

theorem gate_entry (b k : Nat) :
    run 4 (gate b k) =
      some (cfgPatch S (b+1) (cons true (pair false true k zero))) := by
  have he : b+5=5+b := by omega
  unfold gate S cfgPatch D
  rw [he,←rep_append]
  simp only [rep_succ,rep_zero]
  rw [e000]
  simp [patch_blank,rep_succ,pair_succ]
  congr 1
  clear he
  induction b with
  | zero => rfl
  | succ b ih => simp only [rep_succ,ih]

/-- A single certified B first-touch at depth `b+2` in the
    blank-left S path gives an exact failed-query count for EVERY k. -/
theorem all_gate_halts {b t : Nat} {c : Cfg}
    (path : SafePath S (b+1) t c 0)
    (h : (step c).map Cfg.q = some .B) (k : Nat) :
    (∃ hc, run (4+t+1) (gate b k) = some hc ∧
      hc.q = .B ∧ hc.a = true) ∧
    run (4+t+2) (gate b k) = none := by
  have hx := halt_at_first_contact_B path h (cons true (pair false true k zero)) rfl
  obtain ⟨⟨hc,hr,hq,ha⟩,hh⟩ := hx
  refine ⟨⟨hc,?_,hq,ha⟩,?_⟩
  · rw [show 4+t+1=4+(t+1) by omega,run_add,gate_entry]
    exact hr
  · rw [show 4+t+2=4+(t+2) by omega,run_add,gate_entry]
    exact hh

#print axioms SafePath.run_patch
#print axioms halt_at_first_contact_B
#print axioms all_gate_halts

end H023.Frontier
