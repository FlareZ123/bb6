import D1PackedDAGTrie
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6SplitDAG
open BB6Coverage BB6.Agent1NGram BB6.Agent6PackedDAGTrie

/-- Thread the already-read low bits through traversal, instead of building
    nested functions for every trie edge. This admits independently checked subtrees. -/
def allFrom (nodes : Nat → Nat × Nat) : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0,_,_,_,_ => true
  | fuel+1,i,base,stride,f => if i=0 then true else if i=1 then f base else
      let p := nodes (i-2)
      allFrom nodes fuel p.1 base (2*stride) f &&
      allFrom nodes fuel p.2 (base+stride) (2*stride) f

theorem allFrom_eq (nodes : Nat → Nat × Nat) (fuel i base stride : Nat) (f : Nat → Bool) :
    allFrom nodes fuel i base stride f = allD nodes fuel i (fun x => f (base+stride*x)) := by
  induction fuel generalizing i base stride with
  | zero => rfl
  | succ fuel ih =>
    simp only [allFrom,allD]
    split
    · rfl
    · split
      · simp
      · rw [ih,ih]
        congr 1 <;> congr 1 <;> funext x
        · congr 1
          simp only [Nat.mul_assoc]
          ac_rfl
        · congr 1
          simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
          ac_rfl

/-- Every subtree can be proved separately; the exact child identities are
    checked against the lookup, so a generator cannot omit either branch. -/
theorem join (nodes : Nat → Nat × Nat) (fuel i base stride : Nat) (f : Nat → Bool)
    (l r : Nat) (h0 : i ≠ 0) (h1 : i ≠ 1) (hn : nodes (i-2) = (l,r))
    (hl : allFrom nodes fuel l base (2*stride) f = true)
    (hr : allFrom nodes fuel r (base+stride) (2*stride) f = true) :
    allFrom nodes (fuel+1) i base stride f = true := by
  simp only [allFrom,h0,h1,if_false,hn,hl,hr,Bool.true_and]

def rowCheck (p : PartialMachine) (c : DAGCert) (q : Fin 6) (a : Bool) (i : Nat) : Bool :=
  stepD p c q a (i/2^(c.n+1)) (i%2^(c.n+1))

def baseCheck (c : DAGCert) : Bool := edgeOK c.left 0 false && edgeOK c.right 0 false && stateOKD c 0 false 0 0

def checkRows (p : PartialMachine) (c : DAGCert) (q : Fin 6) (a : Bool) : Bool :=
  allFrom c.nodes c.fuel (rowD c q a) 0 1 (rowCheck p c q a)

theorem checkRows_eq (p : PartialMachine) (c : DAGCert) (q : Fin 6) (a : Bool) :
    checkRows p c q a = allD c.nodes c.fuel (rowD c q a) (rowCheck p c q a) := by
  simp only [checkRows,allFrom_eq,Nat.one_mul,Nat.zero_add]

theorem check_of_rows (p : PartialMachine) (c : DAGCert) (hb : baseCheck c = true)
    (hr : ∀ q a, checkRows p c q a = true) : checkD p c = true := by
  unfold checkD
  change (baseCheck c && _) = true
  rw [hb,Bool.true_and]
  apply List.all_eq_true.mpr
  intro q _
  apply List.all_eq_true.mpr
  intro a _
  exact (checkRows_eq p c q a).symm ▸ hr q a

theorem never_of_rows (p : PartialMachine) (c : DAGCert) (hb : baseCheck c = true)
    (hr : ∀ q a, checkRows p c q a = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  BB6.Agent6PackedDAGTrie.never p c (check_of_rows p c hb hr) m hm

#print axioms never_of_rows
end BB6.Agent6SplitDAG
