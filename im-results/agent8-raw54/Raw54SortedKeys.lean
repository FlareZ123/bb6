import Raw54KeyJoin
import Raw54FARChoice

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.SortedKeys
open BB6Coverage BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.OneRDGraft

/-- Unlike FAR choice codes, these digits distinguish assigned halt from
    unassigned. All digits are strictly between 0 and radix 27. -/
def exactCode (t : Option Transition) : Nat :=
  match t with
  | some none => 25
  | _ => choiceCode t

def decodeExact (i : Nat) : Option Transition :=
  if i = 25 then some none else decodeChoice i

theorem exactCode_lt (t : Option Transition) : exactCode t < 26 := by
  rcases t with _|(_|mv)
  · decide
  · decide
  · exact Nat.lt_trans (choiceCode_lt (some (some mv))) (by decide)

@[simp] theorem decodeExact_exactCode (t : Option Transition) : decodeExact (exactCode t) = t := by
  rcases t with _|(_|mv)
  · decide
  · decide
  · have h := choiceCode_lt (some (some mv))
    have hn : choiceCode (some (some mv)) ≠ 25 := by omega
    simpa only [exactCode,decodeExact,hn,ite_false] using decodeChoice_ordinary mv

theorem exactCode_injective : Function.Injective exactCode := by
  intro a b h
  simpa only [decodeExact_exactCode] using congrArg decodeExact h

def encodeKey : List (Option Transition) → Nat
  | [] => 0
  | t::ts => exactCode t+1+27*encodeKey ts

theorem encodeKey_injective : Function.Injective encodeKey := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [encodeKey] at h; omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [encodeKey] at h
    | cons y ys =>
      change exactCode x+1+27*encodeKey xs = exactCode y+1+27*encodeKey ys at h
      have hx := exactCode_lt x
      have hy := exactCode_lt y
      have hd : exactCode x = exactCode y := by omega
      have ht : encodeKey xs = encodeKey ys := by omega
      rw [exactCode_injective hd,ih ht]

/-- A fuel-structural merge suitable for kernel reduction. Even a fuel
    underestimate preserves all members; the zero case concatenates. -/
def mergeN : Nat → List Nat → List Nat → List Nat
  | 0,xs,ys => xs ++ ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | n+1,x::xs,y::ys =>
    if x ≤ y then x :: mergeN n xs (y::ys)
    else y :: mergeN n (x::xs) ys

theorem mem_mergeN (n : Nat) (xs ys : List Nat) (a : Nat) :
    a ∈ mergeN n xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [mergeN]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeN]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeN]
      | cons y ys =>
        by_cases h : x ≤ y <;> simp [mergeN,h,ih,List.mem_cons,or_assoc,or_left_comm,or_comm]

def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [xs] => [xs]
  | xs::ys::rest => mergeN (xs.length+ys.length) xs ys :: mergePairs rest

theorem mem_mergePairs (a : Nat) (xs : List (List Nat)) :
    a ∈ (mergePairs xs).flatten ↔ a ∈ xs.flatten := by
  induction xs using mergePairs.induct with
  | case1 => simp [mergePairs]
  | case2 xs => simp [mergePairs]
  | case3 xs ys rest ih => simp [mergePairs,mem_mergeN,ih,or_assoc]

def mergePasses : Nat → List (List Nat) → List Nat
  | 0,xs => xs.flatten
  | _+1,[] => []
  | _+1,[xs] => xs
  | n+1,x::y::xs => mergePasses n (mergePairs (x::y::xs))

theorem mem_mergePasses (a : Nat) (n : Nat) (xs : List (List Nat)) :
    a ∈ mergePasses n xs ↔ a ∈ xs.flatten := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [mergePasses]
    | cons x xs =>
      cases xs with
      | nil => simp [mergePasses]
      | cons y ys => rw [mergePasses,ih,mem_mergePairs]

def sortedCodes (ks : List (List (Option Transition))) : List Nat :=
  mergePasses ks.length (ks.map fun k => [encodeKey k])

theorem mem_sortedCodes (a : Nat) (ks : List (List (Option Transition))) :
    a ∈ sortedCodes ks ↔ a ∈ ks.map encodeKey := by
  rw [sortedCodes,mem_mergePasses]
  constructor
  · intro h
    obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨k,hk,(List.mem_singleton.mp ha).symm⟩
  · intro h
    obtain ⟨k,hk,he⟩ := List.mem_map.mp h
    exact List.mem_flatten.mpr ⟨[encodeKey k],List.mem_map.mpr ⟨k,hk,rfl⟩,List.mem_singleton.mpr he.symm⟩

theorem sortedKeys_subset {xs ys : List (List (Option Transition))}
    (h : sortedCodes xs = sortedCodes ys) : ∀ k ∈ xs, k ∈ ys := by
  intro k hk
  have hmap : encodeKey k ∈ xs.map encodeKey := List.mem_map.mpr ⟨k,hk,rfl⟩
  have hs : encodeKey k ∈ sortedCodes xs := (mem_sortedCodes _ _).mpr hmap
  rw [h] at hs
  obtain ⟨l,hl,he⟩ := List.mem_map.mp ((mem_sortedCodes _ _).mp hs)
  rw [encodeKey_injective he] at hl
  exact hl

theorem sortedKeysCovered {B : Nat} {xs ys : List (List (Option Transition))}
    (h : sortedCodes xs = sortedCodes ys) (hc : CoveredKeys B ys) : CoveredKeys B xs :=
  subsetCovered (sortedKeys_subset h) hc

#print axioms encodeKey_injective
#print axioms sortedKeys_subset
#print axioms sortedKeysCovered
end BB6.Agent8Raw54.SortedKeys
