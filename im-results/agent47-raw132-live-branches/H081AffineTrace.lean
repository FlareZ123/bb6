import H081AffineRule

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

/-- A trace is checked by matching canonical symbolic tape endpoints and
checking each local macro's arithmetic premises. -/
def traceCheck (cs : List Form) (s : State) : List Rule → State → Bool
  | [], t => decide (canonical cs s=canonical cs t)
  | r::rs,t => r.valid cs && decide (canonical cs s=canonical cs r.src) &&
      traceCheck cs r.dst rs t

theorem trace_cons_checked (cs : List Form) (s t : State) (r : Rule) (rs : List Rule)
    (hv : r.valid cs=true)
    (he : decide (canonical cs s=canonical cs r.src)=true)
    (ht : traceCheck cs r.dst rs t=true) :
    traceCheck cs s (r::rs) t=true := by
  simp only [traceCheck,hv,he,ht,Bool.and_self]

theorem trace_sound {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    (s t : State) (rs : List Rule) (h : traceCheck cs s rs t=true) :
    ∃ k, rs.length≤k ∧ LiveAt k (encode x y s) (encode x y t) := by
  induction rs generalizing s with
  | nil =>
    have he : canonical cs s=canonical cs t := of_decide_eq_true h
    exact ⟨0,by simp,encode x y s,rfl,canonical_eq_sound hc he⟩
  | cons r rs ih =>
    simp only [traceCheck,Bool.and_eq_true] at h
    have he : canonical cs s=canonical cs r.src := of_decide_eq_true h.1.2
    obtain ⟨k,hk,h1⟩ := rule_sound hc r h.1.1
    obtain ⟨l,hl,h2⟩ := ih r.dst h.2
    have h1' := live_adjust (zeq_symm (canonical_eq_sound hc he)) (zeq_refl _) h1
    exact ⟨k+l,by simp only [List.length_cons]; omega,live_join h1' h2⟩

def cone (n m : Form) : List Form :=
  [⟨1,0,0⟩,⟨0,1,0⟩,sub (add n m) (const 100),
    add (sub (scale 3 n) m) (const 9),
    add (sub (scale 13 m) (scale 3 n)) (const 9)]

theorem cone_holds {n m : Form} {x y : Nat}
    (hn : 0≤eval n x y) (hm : 0≤eval m x y)
    (hb : BalancedPair (value n x y) (value m x y)) :
    Holds (cone n m) x y := by
  unfold BalancedPair at hb
  have hn' : eval n x y=(value n x y : Int) := by unfold value; omega
  have hm' : eval m x y=(value m x y : Int) := by unfold value; omega
  intro f hf
  simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · simp [eval]
  · simp [eval]
  · rw [eval_sub,eval_add,eval_const,hn',hm']; omega
  · rw [eval_add,eval_sub,eval_scale,eval_const,hn',hm']; omega
  · rw [eval_add,eval_sub,eval_scale,eval_scale,eval_const,hm',hn']; omega

def third (f : Form) : Form := ⟨f.a/3,f.b/3,f.c/3⟩
def divisible3 (f : Form) : Bool := decide (scale 3 (third f)=f)

theorem divisible3_sound {f : Form} {x y : Nat} (hf : 0≤eval f x y)
    (h : divisible3 f=true) : value f x y%3=0 := by
  have he : scale 3 (third f)=f := of_decide_eq_true h
  have hh := congrArg (fun z => eval z x y) he
  rw [eval_scale] at hh
  have h0 : 0≤eval (third f) x y := by omega
  unfold value
  omega

def pairCheck (cs : List Form) (n m : Form) : Bool :=
  pos cs n && pos cs m && divisible3 m &&
  ge cs (sub (add n m) (const 100)) &&
  ge cs (add (sub (scale 3 n) m) (const 9)) &&
  ge cs (add (sub (scale 13 m) (scale 3 n)) (const 9))

theorem pairCheck_sound {cs : List Form} {n m : Form} {x y : Nat}
    (hc : Holds cs x y) (h : pairCheck cs n m=true) :
    BalancedPair (value n x y) (value m x y) := by
  simp only [pairCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn,hm⟩,hd⟩,hs⟩,h1⟩,h2⟩ := h
  have hn' := pos_sound hc hn
  have hm' := pos_sound hc hm
  have hsum := ge_sound hc hs
  have hupper := ge_sound hc h1
  have hlower := ge_sound hc h2
  rw [eval_sub,eval_add,eval_const] at hsum
  rw [eval_add,eval_sub,eval_scale,eval_const] at hupper
  rw [eval_add,eval_sub,eval_scale,eval_scale,eval_const] at hlower
  have hd' := divisible3_sound (by omega : 0≤eval m x y) hd
  unfold BalancedPair
  refine ⟨value_pos_of_check hc hn,value_pos_of_check hc hm,hd',?_,?_,?_⟩ <;> unfold value <;> omega

def pairState (n m : Form) : State := ⟨[],1,[n,m]⟩

structure Cell where
  n0 : Nat
  ns : Nat
  m0 : Nat
  ms : Nat
  deriving Repr, DecidableEq

def Cell.n (c : Cell) : Form := ⟨(c.ns:Int),0,(c.n0:Int)⟩
def Cell.m (c : Cell) : Form := ⟨0,(c.ms:Int),(c.m0:Int)⟩

theorem cell_n_eval (c : Cell) (x y : Nat) :
    eval c.n x y=((c.n0+c.ns*x : Nat):Int) := by
  simp [eval,Cell.n,Int.add_comm]

theorem cell_m_eval (c : Cell) (x y : Nat) :
    eval c.m x y=((c.m0+c.ms*y : Nat):Int) := by
  simp [eval,Cell.m,Int.add_comm]

theorem cell_n_value (c : Cell) (x y : Nat) :
    value c.n x y=c.n0+c.ns*x := by
  unfold value
  rw [cell_n_eval] <;> rfl

theorem cell_m_value (c : Cell) (x y : Nat) :
    value c.m x y=c.m0+c.ms*y := by
  unfold value
  rw [cell_m_eval] <;> rfl

structure Certificate where
  cell : Cell
  outA : Form
  outB : Form
  rules : List Rule
  deriving Repr

def Certificate.check (c : Certificate) : Bool :=
  let cs := cone c.cell.n c.cell.m
  !c.rules.isEmpty &&
    traceCheck cs (pairState c.cell.n c.cell.m) c.rules (pairState c.outA c.outB) &&
    pairCheck cs c.outA c.outB

theorem certificate_check_of_parts (c : Certificate)
    (hne : c.rules.isEmpty=false)
    (ht : traceCheck (cone c.cell.n c.cell.m) (pairState c.cell.n c.cell.m)
      c.rules (pairState c.outA c.outB)=true)
    (hp : pairCheck (cone c.cell.n c.cell.m) c.outA c.outB=true) :
    c.check=true := by
  simp [Certificate.check,hne,ht,hp]

/-- Universal, original-machine return theorem for an infinite residue
cylinder. Its proof accepts only the finite, exact certificate above. -/
theorem checked_cell_return (c : Certificate) (hc : c.check=true)
    (x y : Nat) (hb : BalancedPair (c.cell.n0+c.cell.ns*x) (c.cell.m0+c.cell.ms*y)) :
    ∃ k a b, 0<k ∧ BalancedPair a b ∧
      LiveAt k (sect [] 1 [c.cell.n0+c.cell.ns*x,c.cell.m0+c.cell.ms*y]) (sect [] 1 [a,b]) := by
  let cs := cone c.cell.n c.cell.m
  have hn : 0≤eval c.cell.n x y := by rw [cell_n_eval]; omega
  have hm : 0≤eval c.cell.m x y := by rw [cell_m_eval]; omega
  have hbal : BalancedPair (value c.cell.n x y) (value c.cell.m x y) := by
    rwa [cell_n_value,cell_m_value]
  have hcs : Holds cs x y := cone_holds hn hm hbal
  simp only [Certificate.check,Bool.and_eq_true] at hc
  obtain ⟨⟨hne,ht⟩,hp⟩ := hc
  have hlen : 0<c.rules.length := by
    cases he : c.rules with
    | nil => simp [he] at hne
    | cons r rs => simp
  obtain ⟨k,hk,hl⟩ := trace_sound hcs _ _ _ ht
  have hb' := pairCheck_sound hcs hp
  refine ⟨k,value c.outA x y,value c.outB x y,by omega,hb',?_⟩
  simpa only [pairState,encode,decode,right,List.map_cons,List.map_nil,cell_n_value,cell_m_value] using hl

#print axioms trace_sound
#print axioms checked_cell_return
end BB6Coverage.Agent47H081.Affine
