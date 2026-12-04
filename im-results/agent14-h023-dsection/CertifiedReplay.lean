import GuardedInternal

namespace H023.Frontier

/-- Arithmetic facts carry no tape. Contact indices and clocks are both
    zero-based: actual contact depth i+1, arrival clock t+1. -/
inductive Fact where
  | u (F t p m : Nat)
  | z (F t p m : Nat)
  | four (F t P q m : Nat)
  | two (F t P q m : Nat)
  | ctr (F t j p r : Nat)
  | g (F t b k : Nat)
  | c (i t p m : Nat)
  | d (i t p m : Nat)
  | ee (i t p : Nat)
  | ez (i t p m : Nat)
  | tc (i t P q m : Nat)
  | bc (i t p : Nat)
  | halt (n : Nat)
  | forever
  deriving Repr, DecidableEq

def Fact.Sound : Fact → Prop
  | .u F t p m => RootAt F t (unary p m)
  | .z F t p m => RootAt F t (cons false (cons false (unary p m)))
  | .four F t P q m => RootAt F t (fourRoot P q m)
  | .two F t P q m => RootAt F t (twoRoot P q m)
  | .ctr F t j p r => At F t (counter j p (2*r+1)) (2*j+1)
  | .g F t b k => At F t (gate b k) (b+2*k+6)
  | .c i t p m => FirstContact i t .C (cons false (unary p m))
  | .d i t p m => FirstContact i t .D (unary p m)
  | .ee i t p => FirstContact i t .E (rep true (2*p+4) zero)
  | .ez i t p m => FirstContact i t .E (cons true (cons true (cons false (unary p m))))
  | .tc i t P q m => FirstContact i t .D (fourRoot P q m)
  | .bc i t p => FirstContact i t .B (rep true (2*p+6) zero)
  | .halt n => BB6Coverage.HaltsAfter H023.Source.selected n
  | .forever => ∀ n, run n S ≠ none

/-- Proofs are erased by the compiler. Every arithmetic result of this
    checker nevertheless has its full source theorem in the kernel. -/
structure Checked where
  fact : Fact
  proof : fact.Sound

def initial : Checked := ⟨.u 0 0 1 8, SafePath.nil S 0⟩

theorem At.gate_future {F t b k : Nat}
    (h : At F t (gate b k) (b+2*k+6)) (hf : F≤b+1) :
    ∀ n, run n S ≠ none := by
  have hp := SafePath.join h (safe_gate_entry b k)
  have he : cfgPatch S (b+1) (cons true (pair false true k zero)) =
      bufferedS (b+1) k := by
    unfold cfgPatch S bufferedS D unary
    rw [patch_blank]
    rfl
  rw [he,show b+2*k+2=b+1+1+2*k by omega] at hp
  exact future_buffer_live hp hf (by omega)

def advance : Checked → Option Checked
  | ⟨.u F t p m,h⟩ =>
    if hm : 3≤m then
      let i := (m-1)/2
      some ⟨.u (F+2*i) (t+zeroCost p i) (p+2*i) (m-2*i),
        RootAt.zero_block h i (by omega)⟩
    else match m with
      | 1 => some ⟨.u (F+5) (t+(4*p+11)) 1 (2*p+6), RootAt.expand h⟩
      | 2 => if hp : 1≤p then
          some ⟨.ctr F (t+(2*p+25)) (p-1) 1 2, by
            have he : p=p-1+1 := by omega
            rw [he] at h
            have hh := RootAt.double_entry h
            simpa only [Fact.Sound,show p-1+1=p by omega] using hh⟩
        else none
      | _ => none
  | ⟨.z F t p m,h⟩ =>
    some ⟨.four (F+5) (t+7) 1 p m,RootAt.zero_expand h⟩
  | ⟨.four F t P q m,h⟩ =>
    some ⟨.two (F+2) (t+(6*P+10)) (P+2) q m,RootAt.four_to_two h⟩
  | ⟨.ctr F t j p r,h⟩ =>
    let o := fastDrain j p r
    if he : o.padded=true then
      some ⟨.z (F+1) (t+o.moves) o.pairs o.ones, by
        simpa only [Fact.Sound,DrainResult.word,he,ite_true,o] using At.drain h⟩
    else
      some ⟨.u (F+1) (t+o.moves) o.pairs o.ones, by
        have hf : o.padded=false := by cases hb : o.padded <;> simp_all
        simpa only [Fact.Sound,DrainResult.word,hf,Bool.false_eq_true,ite_false,o] using At.drain h⟩
  | ⟨.two F t P q m,h⟩ =>
    let i := q/2
    if hq : q%2=0 then
      if hm : 6≤m then
        let b := m-6
        some ⟨.g F (t+(2*P+2+14*i)+3*m+18) b (P+2*i), by
          have he : q=2*i := by omega
          have hf : m=b+6 := by omega
          rw [he,hf] at h
          simpa only [Fact.Sound,show b+6=m by omega] using RootAt.internal_gate h⟩
      else none
    else
      if hm : m=1 then
        some ⟨.ctr F (t+(2*P+2+14*(i+1))+23) (P+2*i+1) 1 2, by
          have he : q=2*i+1 := by omega
          rw [he,hm] at h
          exact RootAt.internal_odd_double h⟩
      else if hm : 2≤m then
        some ⟨.u (F+2) (t+(2*P+2+14*(i+1))+(4*(P+2*i+3)+4))
          (P+2*i+4) (m-1), by
          have he : q=2*i+1 := by omega
          have hf : m=m-2+2 := by omega
          rw [he,hf] at h
          have hh := (RootAt.internal_odd_finish h).1
          simpa only [Fact.Sound,show m-2+1=m-1 by omega] using hh⟩
      else none
  | ⟨.g F t b k,h⟩ =>
    if hf : F≤b+1 then some ⟨.forever,At.gate_future h hf⟩ else none
  | _ => none

/-- A requested historical contact is computed from its producing
    root, not enumerated over the physical interval. -/
def born : Checked → Nat → Option Checked
  | ⟨.u F t p m,h⟩, off =>
    if hm : 3≤m then
      let i := off/2
      if hi : 2*i+3≤m then
        if he : off%2=0 then
          some ⟨.c (F+off) (t+zeroCost p i+6*(p+2*i)+8) (p+2*i+1) (m-2*i-2), by
            simpa only [Fact.Sound,show 2*i=off by omega] using RootAt.C_contact h i hi⟩
        else
          some ⟨.d (F+off) (t+zeroCost p i+6*(p+2*i)+9) (p+2*i+2) (m-2*i-2), by
            simpa only [Fact.Sound,show F+2*i+1=F+off by omega] using RootAt.D_contact h i hi⟩
      else none
    else if hm : m=1 then
      match off with
      | 0 => some ⟨.ee F (t+4*p+6) p,RootAt.expand_E (by simpa only [Fact.Sound,hm] using h)⟩
      | 2 => some ⟨.bc (F+2) (t+4*p+8) p,RootAt.expand_B (by simpa only [Fact.Sound,hm] using h)⟩
      | 4 => some ⟨.d (F+4) (t+4*p+10) 1 (2*p+6),RootAt.expand_D (by simpa only [Fact.Sound,hm] using h)⟩
      | _ => none
    else none
  | ⟨.z F t p m,h⟩,0 =>
    some ⟨.ez F (t+2) p m,RootAt.zero_E h⟩
  | ⟨.z F t p m,h⟩,4 =>
    some ⟨.tc (F+4) (t+6) 1 p m,RootAt.zero_D h⟩
  | ⟨.two F t P q m,h⟩,1 =>
    if hq : q%2=1 then
      if hm : 2≤m then
        let i := q/2
        some ⟨.d (F+1) (t+(2*P+2+14*(i+1))+4*(P+2*i+3)+3) (P+2*i+4) (m-1), by
          have he : q=2*i+1 := by omega
          have hf : m=m-2+2 := by omega
          rw [he,hf] at h
          have hh := (RootAt.internal_odd_finish h).2
          simpa only [Fact.Sound,show m-2+1=m-1 by omega] using hh⟩
      else none
    else none
  | _,_ => none

/-- Transfer a D/T contact into a new root, or ask for its new D birth. -/
def finishD (F t b k u p m : Nat)
    (h : (.g F t b k : Fact).Sound) (hc : (.d (b+1) u (p+1) m : Fact).Sound)
    (birth : Bool) : Checked :=
  have hh := At.gate_finish h hc
  if birth then
    ⟨.d (F+1) (t+4+(u+1)+4*k+3) (p+k+2) m, by
      simpa only [Fact.Sound,unary,←pair_succ,pair_append,
        show k+1+(p+1)=p+k+2 by omega] using hh.2⟩
  else
    ⟨.u (F+2) (t+4+(u+1)+(4*k+4)) (p+k+2) m, by
      simpa only [Fact.Sound,unary,←pair_succ,pair_append,
        show k+1+(p+1)=p+k+2 by omega] using hh.1⟩

def finishT (F t b k u P q m : Nat)
    (h : (.g F t b k : Fact).Sound) (hc : (.tc (b+1) u (P+1) q m : Fact).Sound)
    (birth : Bool) : Checked :=
  have hh := At.gate_finish h hc
  if birth then
    ⟨.tc (F+1) (t+4+(u+1)+4*k+3) (P+k+2) q m, by
      simpa only [Fact.Sound,fourRoot,←pair_succ,pair_append,
        show k+1+(P+1)=P+k+2 by omega] using hh.2⟩
  else
    ⟨.four (F+2) (t+4+(u+1)+(4*k+4)) (P+k+2) q m, by
      simpa only [Fact.Sound,fourRoot,←pair_succ,pair_append,
        show k+1+(P+1)=P+k+2 by omega] using hh.1⟩

/-- Historical lookups are accepted only if the certified contact index
    is exactly the current gate's marker index. -/
def transfer (birth : Bool) : Checked → Checked → Option Checked
  | ⟨.g F t b k,h⟩,⟨.d i u (p+1) m,hc⟩ =>
    if he : i=b+1 then some (finishD F t b k u p m h (he ▸ hc) birth) else none
  | ⟨.g F t b k,h⟩,⟨.tc i u (P+1) q m,hc⟩ =>
    if he : i=b+1 then some (finishT F t b k u P q m h (he ▸ hc) birth) else none
  | ⟨.g F t b (j+2),h⟩,⟨.c i u p m,hc⟩ =>
    if he : i=b+1 ∧ m%2=1 ∧ birth=false then
      some ⟨.ctr F (t+4+(u+1)+9) j (p+2) (m/2), by
        have hc' : (.c (b+1) u p m : Fact).Sound := he.1 ▸ hc
        have hh := At.gate_C h hc'
        have hm : 2*(m/2)+1=m := by omega
        simpa only [Fact.Sound,counter,unary,pair_append,show 2+p=p+2 by omega,hm] using hh⟩
    else none
  | ⟨.g F t b (j+1),h⟩,⟨.ee i u p,hc⟩ =>
    if he : i=b+1 ∧ birth=false then
      some ⟨.ctr F (t+4+(u+1)+5) j 1 (p+1), by
        have hc' : (.ee (b+1) u p : Fact).Sound := he.1 ▸ hc
        have hh := At.gate_E (r:=rep true (2*p+2) zero) h hc'
        simpa only [Fact.Sound,counter,unary,show 2*(p+1)+1=2*p+3 by omega,rep_succ] using hh⟩
    else none
  | ⟨.g F t b (j+1),h⟩,⟨.ez i u p m,hc⟩ =>
    if he : i=b+1 ∧ m%2=1 ∧ birth=false then
      some ⟨.ctr F (t+4+(u+1)+5) j (p+2) (m/2), by
        have hc' : (.ez (b+1) u p m : Fact).Sound := he.1 ▸ hc
        have hh := At.gate_E h hc'
        have hm : 2*(m/2)+1=m := by omega
        simpa only [Fact.Sound,counter,unary,←pair_succ,pair_append,
          show 1+(p+1)=p+2 by omega,hm] using hh⟩
    else none
  | ⟨.g F t b k,h⟩,⟨.bc i u p,hc⟩ =>
    if he : i=b+1 ∧ birth=false then
      some ⟨.halt (6+15+t+4+u+1),At.gate_B_selected h (he.1 ▸ hc)⟩
    else none
  | _,_ => none

inductive Op where
  | next (src : Nat)
  | contact (src off : Nat)
  | gate (src label : Nat) (birth : Bool := false)
  deriving Repr, DecidableEq

def execute (a : Array Checked) : Op → Option Checked
  | .next s => do advance (← a[s]?)
  | .contact s o => do born (← a[s]?) o
  | .gate s c b => do transfer b (← a[s]?) (← a[c]?)

def replayFrom (a : Array Checked) : List Op → Option (Array Checked)
  | [] => some a
  | op::ops => do
    let x ← execute a op
    replayFrom (a.push x) ops

def check (ops : List Op) : Option Fact := do
  let a ← replayFrom #[initial] ops
  let x ← a.back?
  pure x.fact

theorem check_sound {ops : List Op} {f : Fact} (h : check ops=some f) :
    f.Sound := by
  unfold check at h
  cases ha : replayFrom #[initial] ops with
  | none => simp [ha] at h
  | some a =>
    cases hx : a.back? with
    | none => simp [ha,hx] at h
    | some x =>
      simp [ha,hx] at h
      rw [←h]
      exact x.proof

#print axioms check_sound
end H023.Frontier
