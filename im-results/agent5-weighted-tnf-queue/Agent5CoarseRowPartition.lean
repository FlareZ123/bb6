import CachedPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent5CoarseRowPartition
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent4Automata
open BB6.Agent1NGram (Trie bits)

def headCheck (c : Cert) : Bool :=
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  stateOK c 0 false 0 0

def rowPred (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (i : Nat) : Bool :=
  stateStepOK p c q a (i/c.right.edges.size) (i%c.right.edges.size)

def rowCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) : Bool :=
  (row c q a).all (rowPred p c q a)

theorem check_of_rows {p : PartialMachine} {c : Cert}
    (hhead : headCheck c = true) (hr : ∀ q a, rowCheck p c q a = true) :
    check p c = true := by
  have hrows : (List.finRange 6).all (fun q => bits.all (fun a => rowCheck p c q a)) = true :=
    List.all_eq_true.mpr (fun q _ => List.all_eq_true.mpr (fun a _ => hr q a))
  change (headCheck c && (List.finRange 6).all (fun q => bits.all (fun a => rowCheck p c q a))) = true
  rw [hhead, hrows]
  rfl

def trieCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool)
    (stride offset : Nat) (t : Trie) : Bool :=
  t.all (fun i => rowPred p c q a (stride*i+offset))

theorem trie_branch {p : PartialMachine} {c : Cert} {q : Fin 6} {a : Bool}
    {stride offset : Nat} {e o : Trie}
    (h0 : trieCheck p c q a (stride*2) offset e = true)
    (h1 : trieCheck p c q a (stride*2) (stride+offset) o = true) :
    trieCheck p c q a stride offset (.branch e o) = true := by
  simp only [trieCheck, Trie.all, Bool.and_eq_true] at *
  constructor
  · simpa only [Nat.mul_assoc] using h0
  · simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.add_assoc] using h1

theorem row_of_trie {p : PartialMachine} {c : Cert} {q : Fin 6} {a : Bool}
    (h : trieCheck p c q a 1 0 (row c q a) = true) : rowCheck p c q a = true := by
  simpa only [trieCheck,rowCheck,Nat.one_mul,Nat.add_zero] using h

theorem weighted_of_check (B : Nat) (p : PartialMachine) (c : Cert) (h : check p c = true) :
    ∀ m, compatible p m → WeightedBound B m :=
  fun m hm => weighted_never B m (never p c h m hm)

#print axioms check_of_rows
#print axioms trie_branch
#print axioms row_of_trie
#print axioms weighted_of_check
end BB6.Agent5CoarseRowPartition
