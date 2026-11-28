import NGramCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6PackedDAGTrie
open BB6Coverage BB6.Agent1NGram

/-- Node 0 is empty; 1 is the singleton zero. All other indices name
    pairs of child indices. Fuel makes every input finite, even a cyclic
    or malformed graph. The semantic proof therefore trusts no DAG property. -/
def expand (nodes : Nat → Nat × Nat) : Nat → Nat → Trie
  | 0,_ => .empty
  | fuel+1,i => if i=0 then .empty else if i=1 then .leaf else
      let p := nodes (i-2)
      .branch (expand nodes fuel p.1) (expand nodes fuel p.2)

def hasD (nodes : Nat → Nat × Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | fuel+1,i,x => if i=0 then false else if i=1 then x == 0 else
      let p := nodes (i-2)
      if x%2=0 then hasD nodes fuel p.1 (x/2) else hasD nodes fuel p.2 (x/2)

def allD (nodes : Nat → Nat × Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0,_,_ => true
  | fuel+1,i,f => if i=0 then true else if i=1 then f 0 else
      let p := nodes (i-2)
      allD nodes fuel p.1 (fun x => f (2*x)) && allD nodes fuel p.2 (fun x => f (2*x+1))

theorem has_eq (nodes : Nat → Nat × Nat) (fuel i x : Nat) :
    hasD nodes fuel i x = (expand nodes fuel i).has x := by
  induction fuel generalizing i x with
  | zero => rfl
  | succ fuel ih =>
    simp only [hasD,expand]
    split <;> rename_i h
    · rfl
    · split
      · rfl
      · simp [Trie.has,ih]

theorem all_eq (nodes : Nat → Nat × Nat) (fuel i : Nat) (f : Nat → Bool) :
    allD nodes fuel i f = (expand nodes fuel i).all f := by
  induction fuel generalizing i f with
  | zero => rfl
  | succ fuel ih =>
    simp only [allD,expand]
    split
    · rfl
    · split
      · rfl
      · simp only [Trie.all,ih]

/-- Constant-width packed node pairs, grouped into small integers.
    This is only an input representation; soundness holds for every lookup. -/
def packedNodes (bits stride : Nat) (chunks : Array Nat) (i : Nat) : Nat × Nat :=
  let x := ((chunks.getD (i/stride) 0) >>> (2*bits*(i%stride))) % (2^(2*bits))
  (x%2^bits,x/2^bits)

structure DAGCert where
  n : Nat
  left : Nat
  right : Nat
  fuel : Nat
  nodes : Nat → Nat × Nat
  roots : Array Nat

def DAGCert.toCert (c : DAGCert) : Cert :=
  ⟨c.n,c.left,c.right,c.roots.map (expand c.nodes c.fuel)⟩

def rowD (c : DAGCert) (q : Fin 6) (a : Bool) : Nat :=
  c.roots.getD (2*q.val+a.toNat) 0

theorem getD_opt {α : Type} (xs : Array α) (i : Nat) (d : α) :
    xs.getD i d = xs[i]?.getD d := by
  unfold Array.getD
  split
  next h => rw [Array.getElem?_eq_getElem h]; rfl
  next h => rw [Array.getElem?_eq_none (by omega)]; rfl

theorem row_eq (c : DAGCert) (q : Fin 6) (a : Bool) :
    expand c.nodes c.fuel (rowD c q a) = row c.toCert q a := by
  change expand c.nodes c.fuel (c.roots.getD (2*q.val+a.toNat) 0) =
    (c.roots.map (expand c.nodes c.fuel)).getD (2*q.val+a.toNat) .empty
  rw [getD_opt,getD_opt,Array.getElem?_map]
  cases c.roots[2*q.val+a.toNat]? with
  | none => cases c.fuel <;> rfl
  | some i => rfl

def stateOKD (c : DAGCert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  hasD c.nodes c.fuel (rowD c q a) (r+2^(c.n+1)*l)

theorem state_eq (c : DAGCert) (q : Fin 6) (a : Bool) (l r : Nat) :
    stateOKD c q a l r = stateOK c.toCert q a l r := by
  simp only [stateOKD,stateOK,has_eq,row_eq,DAGCert.toCert]

def stepD (p : PartialMachine) (c : DAGCert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  match p (q,a) with
  | some (some mv) =>
    if mv.right then
      edgeOK c.left (push c.n mv.write l) (far c.n l) &&
        bits.all (fun e => !edgeOK c.right r e ||
          stateOKD c mv.next (head r) (push c.n mv.write l) (pop c.n r e))
    else
      edgeOK c.right (push c.n mv.write r) (far c.n r) &&
        bits.all (fun e => !edgeOK c.left l e ||
          stateOKD c mv.next (head l) (pop c.n l e) (push c.n mv.write r))
  | _ => false

theorem step_eq (p : PartialMachine) (c : DAGCert) (q : Fin 6) (a : Bool) (l r : Nat) :
    stepD p c q a l r = stateStepOK p c.toCert q a l r := by
  simp only [stepD,stateStepOK,state_eq,DAGCert.toCert]
  rfl

def checkD (p : PartialMachine) (c : DAGCert) : Bool :=
  edgeOK c.left 0 false && edgeOK c.right 0 false && stateOKD c 0 false 0 0 &&
    (List.finRange 6).all (fun q => bits.all (fun a =>
      allD c.nodes c.fuel (rowD c q a) (fun i => stepD p c q a (i/2^(c.n+1)) (i%2^(c.n+1)))))

theorem check_eq (p : PartialMachine) (c : DAGCert) : checkD p c = check p c.toCert := by
  simp only [checkD,check,state_eq,all_eq,row_eq,step_eq,DAGCert.toCert]

theorem never (p : PartialMachine) (c : DAGCert) (h : checkD p c = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  BB6.Agent1NGram.never p c.toCert ((check_eq p c).symm ▸ h) m hm

#print axioms never
end BB6.Agent6PackedDAGTrie
