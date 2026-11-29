import TwoSidedAutomata
import PaddedMacroCounter

namespace BB6.Agent43.MacroStack
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent4Automata

/-- An arbitrary-tail macro prefix decision tree. Failure branches are permitted
only if abstract reachability excludes them. The tree is independent of the
machine; every successful leaf must separately prove its exact finite run. -/
inductive Tree where
  | fail
  | leaf (cost : Nat) (outL outR : List Bool)
  | left (zero one : Tree)
  | right (zero one : Tree)

def depth : Tree → Nat
  | .fail | .leaf .. => 0
  | .left a b | .right a b => 1 + max (depth a) (depth b)

def Sound (p : PartialMachine) (lp rp : List Bool) : Tree → Prop
  | .fail => True
  | .leaf n ol or => 0 < n ∧ ∀ L R, run0 p n ⟨0,lp++L,rp++R⟩ = some ⟨0,ol++L,or++R⟩
  | .left a b => Sound p (lp++[false]) rp a ∧ Sound p (lp++[true]) rp b
  | .right a b => Sound p lp (rp++[false]) a ∧ Sound p lp (rp++[true]) b

structure Certificate where
  left : Stack
  right : Stack
  rows : Array (List Nat)

def allowed (c : Certificate) (l r : Nat) : Bool :=
  (c.rows.getD l []).contains r

def pushWord (s : Stack) : List Bool → Nat → Nat
  | [],i => i
  | b::w,i => s.push (pushWord s w i) b

def pushOK (s : Stack) : List Bool → Nat → Bool
  | [],i => decide (i < s.edges.size)
  | b::w,i =>
    let j := pushWord s w i
    let k := s.push j b
    pushOK s w i && decide (k < s.edges.size) && (s.pop k).contains (b,j)

theorem push_sound {s : Stack} {w t : List Bool} {i : Nat}
    (hc : pushOK s w i = true) (ht : s.Tape t i) :
    s.Tape (w++t) (pushWord s w i) := by
  induction w with
  | nil => exact ht
  | cons b w ih =>
    simp only [pushOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hc
    exact ⟨hc.1.2,_,ih hc.1.1,hc.2⟩

def checkTree (c : Certificate) : Tree → Nat → Nat → Bool
  | .fail,_,_ => false
  | .leaf _ ol or,l,r =>
    pushOK c.left ol l && pushOK c.right or r && allowed c (pushWord c.left ol l) (pushWord c.right or r)
  | .left a b,l,r => (c.left.pop l).all (fun e => if e.1 then checkTree c b e.2 r else checkTree c a e.2 r)
  | .right a b,l,r => (c.right.pop r).all (fun e => if e.1 then checkTree c b l e.2 else checkTree c a l e.2)

def check (c : Certificate) (t : Tree) : Bool :=
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  allowed c 0 0 && (List.range c.rows.size).all (fun l =>
    (c.rows.getD l []).all (fun r => checkTree c t l r))

theorem checked {c : Certificate} {t : Tree} {l r : Nat}
    (h : check c t = true) (ha : allowed c l r = true) : checkTree c t l r = true := by
  have hl : l < c.rows.size := by
    by_cases hn : l < c.rows.size
    · exact hn
    · simp [allowed, Array.getD, hn] at ha
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  exact h.2 l (List.mem_range.mpr hl) r (List.contains_iff_mem.mp ha)

/-- Sound traversal for lists long enough that the decision tree does not need
implicit blank padding. Each side loses at most the tree depth. -/
theorem traverse {p : PartialMachine} {c : Certificate} {t : Tree} {lp rp L R : List Bool} {i j : Nat}
    (hs : Sound p lp rp t) (hc : checkTree c t i j = true)
    (hl : c.left.Tape L i) (hr : c.right.Tape R j)
    (hL : depth t ≤ L.length) (hR : depth t ≤ R.length) :
    ∃ n L' R' i' j', 0 < n ∧
      run0 p n ⟨0,lp++L,rp++R⟩ = some ⟨0,L',R'⟩ ∧
      c.left.Tape L' i' ∧ c.right.Tape R' j' ∧ allowed c i' j' = true ∧
      L.length ≤ L'.length + depth t ∧ R.length ≤ R'.length + depth t := by
  induction t generalizing lp rp L R i j with
  | fail => simp [checkTree] at hc
  | leaf n ol or =>
    obtain ⟨hp,he⟩ := hs
    simp only [checkTree,Bool.and_eq_true] at hc
    refine ⟨n,ol++L,or++R,_,_,hp,he L R,push_sound hc.1.1 hl,push_sound hc.1.2 hr,hc.2,?_,?_⟩
    all_goals simp [depth]
  | left a b ia ib =>
    cases L with
    | nil => simp [depth] at hL
    | cons x L =>
      obtain ⟨_,k,hk,hmem⟩ := hl
      have hd : depth a ≤ L.length ∧ depth b ≤ L.length := by
        simp only [depth,List.length_cons] at hL
        omega
      have hdR : depth a ≤ R.length ∧ depth b ≤ R.length := by
        simp only [depth] at hR
        omega
      simp only [checkTree] at hc
      have he := List.all_eq_true.mp hc (x,k) hmem
      cases x with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at he
        obtain ⟨n,U,V,u,v,hp,hm,hu,hv,ha,hlen1,hlen2⟩ := ia hs.1 he hk hr hd.1 hdR.1
        refine ⟨n,U,V,u,v,hp,?_,hu,hv,ha,?_,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using hm
        · simp only [List.length_cons,depth]; omega
        · simp only [depth]; omega
      | true =>
        simp only [ite_true] at he
        obtain ⟨n,U,V,u,v,hp,hm,hu,hv,ha,hlen1,hlen2⟩ := ib hs.2 he hk hr hd.2 hdR.2
        refine ⟨n,U,V,u,v,hp,?_,hu,hv,ha,?_,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using hm
        · simp only [List.length_cons,depth]; omega
        · simp only [depth]; omega
  | right a b ia ib =>
    cases R with
    | nil => simp [depth] at hR
    | cons x R =>
      obtain ⟨_,k,hk,hmem⟩ := hr
      have hd : depth a ≤ R.length ∧ depth b ≤ R.length := by
        simp only [depth,List.length_cons] at hR
        omega
      have hdL : depth a ≤ L.length ∧ depth b ≤ L.length := by
        simp only [depth] at hL
        omega
      simp only [checkTree] at hc
      have he := List.all_eq_true.mp hc (x,k) hmem
      cases x with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at he
        obtain ⟨n,U,V,u,v,hp,hm,hu,hv,ha,hlen1,hlen2⟩ := ia hs.1 he hl hk hdL.1 hd.1
        refine ⟨n,U,V,u,v,hp,?_,hu,hv,ha,?_,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using hm
        · simp only [depth]; omega
        · simp only [List.length_cons,depth]; omega
      | true =>
        simp only [ite_true] at he
        obtain ⟨n,U,V,u,v,hp,hm,hu,hv,ha,hlen1,hlen2⟩ := ib hs.2 he hl hk hdL.2 hd.2
        refine ⟨n,U,V,u,v,hp,?_,hu,hv,ha,?_,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using hm
        · simp only [depth]; omega
        · simp only [List.length_cons,depth]; omega

theorem blank_tape {s : Stack} (h : 0 < s.edges.size) (hb : (false,0) ∈ s.pop 0) (n : Nat) :
    s.Tape (List.replicate n false) 0 := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih => exact ⟨h,0,ih,hb⟩

theorem live {p : PartialMachine} {c : Certificate} {t : Tree}
    (hs : Sound p [] [] t) (hc : check c t = true)
    (n : Nat) {L R : List Bool} {i j : Nat}
    (hl : c.left.Tape L i) (hr : c.right.Tape R j) (ha : allowed c i j = true)
    (hL : depth t * n ≤ L.length) (hR : depth t * n ≤ R.length) :
    ∃ k U V, n ≤ k ∧ run0 p k ⟨0,L,R⟩ = some ⟨0,U,V⟩ := by
  induction n generalizing L R i j with
  | zero => exact ⟨0,L,R,by omega,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hL hR
    obtain ⟨k,U,V,u,v,hp,hm,hu,hv,ha',hlen1,hlen2⟩ := traverse hs (checked hc ha) hl hr (by omega) (by omega)
    obtain ⟨k',U',V',hkn,hm'⟩ := ih hu hv ha' (by omega) (by omega)
    exact ⟨k+k',U',V',by omega,join0 hm hm'⟩

theorem never (p : PartialMachine) (c : Certificate) (t : Tree)
    (hs : Sound p [] [] t) (hc : check c t = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  have h := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  let L := List.replicate (depth t * n) false
  obtain ⟨k,U,V,hkn,hk⟩ := live hs hc n (L:=L) (R:=L) (blank_tape h.1.1.1.1.1 h.1.1.1.2 _) (blank_tape h.1.1.1.1.2 h.1.1.2 _) h.1.2 (by simp [L]) (by simp [L])
  let z : Z := ⟨0,0,L,L⟩
  have hz := (run_project p k z).trans hk
  cases he : zrun p k z with
  | none => simp [he] at hz
  | some w =>
    have hrun := zrun_sound p m hm k z w he
    have hb : embed z = blank := BB6.Agent43.PaddedMacroCounter.padded_blank _ _ (by simp [L]) (by simp [L])
    rw [hb,show k=n+(k-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (k-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl
#print axioms never
end BB6.Agent43.MacroStack
