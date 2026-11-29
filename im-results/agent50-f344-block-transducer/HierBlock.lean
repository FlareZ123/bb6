import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent50HierBlock
open BB6Coverage BB6Coverage.Agent31Pump

/-- Fixed-width, low physical address first; leading zeroes are retained. -/
def word : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,w => (w%2 == 1) :: word n (w/2)

theorem word_length (n w : Nat) : (word n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [word,ih]

theorem word_cat (n m a b : Nat) (ha : a < 2^n) :
    word (n+m) (a+2^n*b) = word n a ++ word m b := by
  induction n generalizing a with
  | zero =>
    have e : a=0 := by simpa using ha
    subst a
    simp [word]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega]
    rw [word,word,List.cons_append]
    have hp : 2^(n+1)*b = 2*(2^n*b) := by rw [Nat.pow_succ]; ac_rfl
    rw [hp,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    rw [ih (a/2) (by rw [Nat.pow_succ] at ha; omega)]

theorem word_split (n m w : Nat) :
    word (n+m) w = word n (w%2^n) ++ word m (w/2^n) := by
  have h := word_cat n m (w%2^n) (w/2^n) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rwa [Nat.mod_add_div] at h

/-- Offset 0 means immediately left of the block; 1..length are internal,
    length+1 means immediately right. Tails are arbitrary, including []. -/
def loc (q : Fin 6) (w : List Bool) (h : Nat) (L R : List Bool) : Z0 :=
  if h ≤ w.length then
    ⟨q,(w.take h).reverse++L,w.drop h++R⟩
  else ⟨q,R.headD false::(w.reverse++L),R.tail⟩

theorem loc_low (q : Fin 6) (u v : List Bool) (h : Nat) (L R : List Bool)
    (hv : v ≠ []) (hh : h ≤ u.length+1) :
    loc q u h L (v++R) = loc q (u++v) h L R := by
  by_cases hu : h ≤ u.length
  · have hab : h ≤ (u++v).length := by simp <;> omega
    simp only [loc,hu,hab,ite_true,List.take_append_of_le_length hu,
      List.drop_append_of_le_length hu,List.append_assoc]
  · have he : h=u.length+1 := by omega
    subst h
    cases v with
    | nil => contradiction
    | cons b v =>
      have hab : u.length+1 ≤ (u++b::v).length := by simp <;> omega
      simp [loc,hu,hab,List.take_append,List.drop_append,List.take_of_length_le,List.drop_of_length_le,
        List.reverse_append,List.append_assoc]

theorem loc_high (q : Fin 6) (u v : List Bool) (h : Nat) (L R : List Bool) :
    loc q v h (u.reverse++L) R = loc q (u++v) (u.length+h) L R := by
  by_cases hv : h ≤ v.length
  · have hab : u.length+h ≤ (u++v).length := by simp <;> omega
    simp [loc,hv,hab,List.take_append,List.drop_append,List.take_of_length_le,
      List.reverse_append,List.append_assoc]
  · have hab : ¬u.length+h ≤ (u++v).length := by simp <;> omega
    simp [loc,hv,hab,List.reverse_append,List.append_assoc]

structure Local where
  q : Fin 6
  h : Nat
  w : Nat
  deriving DecidableEq, Repr
structure Summary where
  a : Local
  b : Local
  cost : Nat
  deriving DecidableEq, Repr

def cfg (n : Nat) (z : Local) (L R : List Bool) : Z0 := loc z.q (word n z.w) z.h L R

def Good (p : PartialMachine) (n : Nat) (s : Summary) : Prop :=
  ∀ L R, run0 p s.cost (cfg n s.a L R) = some (cfg n s.b L R)

/-- Single-cell transition. The resulting head may exit in either direction. -/
def single (p : PartialMachine) (a : Local) : Option Summary :=
  if a.h=1 then
    ((p (a.q,a.w%2 == 1)).bind id).map fun mv =>
      ⟨a,⟨mv.next,if mv.right then 2 else 0,mv.write.toNat⟩,1⟩
  else none

theorem single_sound (p : PartialMachine) (a : Local) (s : Summary)
    (h : single p a = some s) : Good p 1 s := by
  unfold single at h
  split at h
  · rename_i ha
    cases hm : (p (a.q,a.w%2 == 1)).bind id with
    | none => simp [hm] at h
    | some mv =>
      simp only [hm,Option.map_some,Option.some.injEq] at h
      subst s
      intro L R
      cases hd : mv.right <;> cases hw : mv.write <;>
        simp [cfg,word,loc,ha,run0,step0,hm,move0,hd,hw,Bool.toNat]
  · contradiction

/-- Apply an authenticated half-block summary to the containing block.
The half starts inside its block and ends inside or at an adjacent cell. -/
def applyChild (n : Nat) (z : Local) (s : Summary) : Option Local :=
  if n=0 ∨ s.b.h>n+1 ∨ s.b.w≥2^n then none
  else if z.h=0 ∨ z.h>n+n then none
  else if z.h≤n then
    if s.a = ⟨z.q,z.h,z.w%2^n⟩ then
      some ⟨s.b.q,s.b.h,s.b.w+2^n*(z.w/2^n)⟩
    else none
  else if s.a = ⟨z.q,z.h-n,z.w/2^n⟩ then
    some ⟨s.b.q,n+s.b.h,z.w%2^n+2^n*s.b.w⟩
  else none

theorem applyChild_sound (p : PartialMachine) (n : Nat) (z z' : Local) (s : Summary)
    (hg : Good p n s) (h : applyChild n z s = some z') :
    Good p (n+n) ⟨z,z',s.cost⟩ := by
  unfold applyChild at h
  split at h
  · contradiction
  · rename_i hb
    have hn : n ≠ 0 := by omega
    have hw : s.b.w < 2^n := by omega
    have hh : s.b.h ≤ n+1 := by omega
    split at h
    · contradiction
    · rename_i hz
      split at h
      · rename_i hl
        split at h
        · rename_i ha
          have hz' := Option.some.inj h
          subst z'
          intro L R
          have hv : word n (z.w/2^n) ≠ [] := by
            intro he; have e := word_length n (z.w/2^n); rw [he] at e; simp at e; omega
          have g := hg L (word n (z.w/2^n)++R)
          unfold cfg at g ⊢
          rw [ha] at g
          simp only at g
          rw [loc_low _ _ _ _ _ _ hv (by rw [word_length]; omega),
              loc_low _ _ _ _ _ _ hv (by rwa [word_length])] at g
          rw [word_split n n z.w,word_cat n n s.b.w (z.w/2^n) hw]
          exact g
        · contradiction
      · rename_i hl
        split at h
        · rename_i ha
          have hz' := Option.some.inj h
          subst z'
          intro L R
          have g := hg ((word n (z.w%2^n)).reverse++L) R
          unfold cfg at g ⊢
          rw [ha] at g
          simp only at g
          rw [loc_high,loc_high,word_length] at g
          rw [word_split n n z.w,word_cat n n (z.w%2^n) s.b.w (Nat.mod_lt _ (Nat.two_pow_pos _))]
          have he : n+(z.h-n)=z.h := by omega
          simpa only [he] using g
        · contradiction

/-- Immutable binary lookup tree. Child IDs are read least-significant bit
first; no array indexing or unchecked external computation is trusted. -/
inductive Bank where
  | empty
  | leaf (s : Summary) (refs : List Nat)
  | fork (l r : Bank)
  deriving Repr

def lookup : Bank → Nat → Option Summary
  | .empty,_ => none
  | .leaf s _,i => if i=0 then some s else none
  | .fork l r,i => if i%2=0 then lookup l (i/2) else lookup r (i/2)

def BankGood (p : PartialMachine) (n : Nat) (t : Bank) : Prop :=
  ∀ i s, lookup t i = some s → Good p n s

theorem empty_good (p : PartialMachine) (n : Nat) : BankGood p n .empty := by
  intro i s h; cases h

theorem leaf_good (p : PartialMachine) (n : Nat) (s : Summary) (refs : List Nat)
    (h : Good p n s) : BankGood p n (.leaf s refs) := by
  intro i t ht
  simp only [lookup] at ht
  split at ht
  · cases ht; exact h
  · contradiction

theorem fork_good {p : PartialMachine} {n : Nat} {l r : Bank}
    (hl : BankGood p n l) (hr : BankGood p n r) : BankGood p n (.fork l r) := by
  intro i s h
  simp only [lookup] at h
  split at h
  · exact hl _ _ h
  · exact hr _ _ h

/-- Check the child chain against the containing tape, including exact costs.
A missing lookup, wrong entry, or read outside the region is a failure. -/
def scan (n : Nat) (bank : Bank) (z : Local) : List Nat → Option (Local × Nat)
  | [] => some (z,0)
  | i::is =>
    match lookup bank i with
    | none => none
    | some s => match applyChild n z s with
      | none => none
      | some z' => match scan n bank z' is with
        | none => none
        | some (b,k) => some (b,s.cost+k)

theorem scan_sound {p : PartialMachine} {n : Nat} {bank : Bank}
    (hbank : BankGood p n bank) (a b : Local) (k : Nat) (refs : List Nat)
    (h : scan n bank a refs = some (b,k)) : Good p (n+n) ⟨a,b,k⟩ := by
  induction refs generalizing a k with
  | nil =>
    simp only [scan,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨ha,hk⟩ := h
    subst b; subst k
    intro L R; rfl
  | cons i is ih =>
    cases hs : lookup bank i with
    | none => simp [scan,hs] at h
    | some s =>
      cases ht : applyChild n a s with
      | none => simp [scan,hs,ht] at h
      | some t =>
        cases hc : scan n bank t is with
        | none => simp [scan,hs,ht,hc] at h
        | some v =>
          obtain ⟨u,j⟩ := v
          simp only [scan,hs,ht,hc,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨hu,hk⟩ := h
          subst u; subst k
          intro L R
          exact join0 (applyChild_sound p n a t s (hbank i s hs) ht L R) (ih t j hc L R)

def checkBase (p : PartialMachine) : Bank → Bool
  | .empty => true
  | .leaf s _ => single p s.a == some s
  | .fork l r => checkBase p l && checkBase p r

theorem base_sound (p : PartialMachine) (bank : Bank) (h : checkBase p bank = true) : BankGood p 1 bank := by
  induction bank with
  | empty => exact empty_good p 1
  | leaf s refs => exact leaf_good p 1 s refs (single_sound p s.a s (by simpa [checkBase] using h))
  | fork l r il ir =>
    simp only [checkBase,Bool.and_eq_true] at h
    exact fork_good (il h.1) (ir h.2)

def checkLevel (n : Nat) (prev : Bank) : Bank → Bool
  | .empty => true
  | .leaf s refs => scan n prev s.a refs == some (s.b,s.cost)
  | .fork l r => checkLevel n prev l && checkLevel n prev r

theorem level_sound {p : PartialMachine} {n : Nat} {prev : Bank}
    (hprev : BankGood p n prev) (bank : Bank) (h : checkLevel n prev bank = true) :
    BankGood p (n+n) bank := by
  induction bank with
  | empty => exact empty_good p _
  | leaf s refs =>
    obtain ⟨a,b,k⟩ := s
    exact leaf_good p _ _ _ (scan_sound hprev a b k refs (by simpa [checkLevel] using h))
  | fork l r il ir =>
    simp only [checkLevel,Bool.and_eq_true] at h
    exact fork_good (il h.1) (ir h.2)

#print axioms single_sound
#print axioms applyChild_sound
#print axioms scan_sound
#print axioms base_sound
#print axioms level_sound
end BB6.Agent50HierBlock
