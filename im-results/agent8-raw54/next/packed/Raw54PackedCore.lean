import Lean.Elab.Tactic.Omega
set_option autoImplicit false
namespace BB6.Agent8Raw54.Packed

inductive Tree where
  | empty
  | leaf (start len bits : Nat)
  | branch (pivot : Nat) (lo hi : Tree)

def field (w bits i : Nat) : Nat := (bits / (2^(w*i))) % (2^w)

def Tree.get (w : Nat) : Tree → Nat → Nat
  | .empty, _ => 0
  | .leaf start len bits, i =>
    if start ≤ i ∧ i < start+len then field w bits (i-start) else 0
  | .branch pivot lo hi, i => if i < pivot then lo.get w i else hi.get w i

def Tree.all (w : Nat) (f : Nat → Nat → Bool) : Tree → Bool
  | .empty => true
  | .leaf start len bits => (List.range len).all fun j =>
      let v := field w bits j
      v == 0 || f (start+j) v
  | .branch _ lo hi => lo.all w f && hi.all w f

theorem Tree.all_sound {w : Nat} {f : Nat → Nat → Bool} {t : Tree} {i : Nat}
    (h : t.all w f = true) (hn : t.get w i ≠ 0) : f i (t.get w i) = true := by
  induction t with
  | empty => exact False.elim (hn rfl)
  | leaf start len bits =>
    by_cases hi : start ≤ i ∧ i < start+len
    · simp only [Tree.get, hi] at hn ⊢
      have hj : i-start < len := by omega
      have hh := List.all_eq_true.mp h (i-start) (List.mem_range.mpr hj)
      have he : start+(i-start) = i := by omega
      change (field w bits (i-start) == 0 || f (start+(i-start)) (field w bits (i-start))) = true at hh
      rw [he] at hh
      simp only [Bool.or_eq_true, beq_iff_eq] at hh
      exact hh.resolve_left hn
    · exact False.elim (hn (by simp [Tree.get,hi]))
  | branch pivot lo hi hlo hhi =>
    simp only [Tree.all,Bool.and_eq_true] at h
    by_cases hp : i < pivot
    · simp only [Tree.get,hp,ite_true] at hn ⊢
      exact hlo h.1 hn
    · simp only [Tree.get,hp,ite_false] at hn ⊢
      exact hhi h.2 hn

structure Vec where
  width : Nat
  tree : Tree

def Vec.get (v : Vec) (i : Nat) : Nat := v.tree.get v.width i

structure Lists where
  lenBits : Nat
  index : Vec
  data : Vec

def Lists.decode (a : Lists) (v : Nat) : List Nat :=
  (List.range (v % (2^a.lenBits))).map fun j => a.data.get (v / (2^a.lenBits) + j)

def Lists.get (a : Lists) (i : Nat) : List Nat := a.decode (a.index.get i)

theorem Lists.index_ne_zero {a : Lists} {i x : Nat} (h : x ∈ a.get i) : a.index.get i ≠ 0 := by
  intro hz
  simp [Lists.get,Lists.decode,hz] at h

-- Binary search need only be sound; sorted generated rows make it complete.
def search (v : Vec) (x start len : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    if len = 0 then false else
      let mid := len/2
      let y := v.get (start+mid)
      if x == y then true else
      if x < y then search v x start mid fuel
      else search v x (start+mid+1) (len-mid-1) fuel

theorem search_sound {v : Vec} {x start len fuel : Nat}
    (h : search v x start len fuel = true) : ∃ j < len, v.get (start+j) = x := by
  induction fuel generalizing start len with
  | zero => simp [search] at h
  | succ fuel ih =>
    by_cases hz : len = 0
    · simp [search,hz] at h
    · simp only [search,hz,ite_false] at h
      by_cases he : x = v.get (start+len/2)
      · exact ⟨len/2,by omega,he.symm⟩
      · simp only [beq_iff_eq,he,ite_false] at h
        by_cases hl : x < v.get (start+len/2)
        · simp only [hl,ite_true] at h
          obtain ⟨j,hj,hv⟩ := ih h
          exact ⟨j,by omega,hv⟩
        · simp only [hl,ite_false] at h
          obtain ⟨j,hj,hv⟩ := ih h
          refine ⟨len/2+1+j,by omega,?_⟩
          have eq : start+(len/2+1+j) = start+len/2+1+j := by omega
          exact eq ▸ hv

def Lists.containsFast (a : Lists) (i x : Nat) : Bool :=
  let v := a.index.get i
  search a.data x (v / (2^a.lenBits)) (v % (2^a.lenBits)) (a.lenBits+1)

theorem Lists.containsFast_sound {a : Lists} {i x : Nat}
    (h : a.containsFast i x = true) : x ∈ a.get i := by
  obtain ⟨j,hj,hv⟩ := search_sound h
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,hv⟩

structure Graph where
  delta : Vec
  incoming : Lists

def push (g : Graph) (i : Nat) (b : Bool) : Nat := g.delta.get (2*i+b.toNat)

def preds (g : Graph) (i : Nat) : List (Bool × Nat) :=
  (g.incoming.get i).map fun n => (n%2 == 1,n/2)

def edgeOK (g : Graph) (i : Nat) (b : Bool) (j : Nat) : Bool := decide ((b,j) ∈ preds g i)

structure Cert where
  left : Graph
  right : Graph
  rows : Lists

structure Move where
  write : Bool
  right : Bool
  next : Fin 6

def Table := Fin 6 → Bool → Option Move

def key (q : Fin 6) (a : Bool) (l : Nat) : Nat := 12*l+2*q.val+a.toNat

def stateOK (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  c.rows.containsFast (key q a l) r

def stateStepOK (p : Table) (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  match p q a with
  | none => false
  | some mv =>
    if mv.right then
      edgeOK c.left (push c.left l mv.write) mv.write l &&
        (preds c.right r).all (fun e => stateOK c mv.next e.1 (push c.left l mv.write) e.2)
    else
      edgeOK c.right (push c.right r mv.write) mv.write r &&
        (preds c.left l).all (fun e => stateOK c mv.next e.1 e.2 (push c.right r mv.write))

def rowCheck (p : Table) (c : Cert) (k v : Nat) : Bool :=
  let q : Fin 6 := ⟨k/2%6, Nat.mod_lt _ (by decide)⟩
  let a := k%2 == 1
  let l := k/12
  (c.rows.decode v).all (stateStepOK p c q a l)

def checkRows (p : Table) (c : Cert) : Bool := c.rows.index.tree.all c.rows.index.width (rowCheck p c)

def checkStart (c : Cert) : Bool := edgeOK c.left 0 false 0 && edgeOK c.right 0 false 0 && stateOK c 0 false 0 0

def check (p : Table) (c : Cert) : Bool := checkStart c && checkRows p c

theorem key_div (q : Fin 6) (a : Bool) (l : Nat) : key q a l / 12 = l := by
  have hq := q.isLt
  cases a <;> simp [key,Bool.toNat] <;> omega

theorem key_state (q : Fin 6) (a : Bool) (l : Nat) : key q a l / 2 % 6 = q.val := by
  have hq := q.isLt
  cases a <;> simp [key,Bool.toNat] <;> omega

theorem key_read (q : Fin 6) (a : Bool) (l : Nat) : (key q a l % 2 == 1) = a := by
  cases a <;> simp [key,Bool.toNat] <;> omega

theorem state_checked {p : Table} {c : Cert} {q : Fin 6} {a : Bool} {l r : Nat}
    (h : checkRows p c = true) (hs : stateOK c q a l r = true) : stateStepOK p c q a l r = true := by
  have hm : r ∈ c.rows.get (key q a l) := Lists.containsFast_sound hs
  have hn := Lists.index_ne_zero hm
  have hh := Tree.all_sound h hn
  change rowCheck p c (key q a l) (c.rows.index.get (key q a l)) = true at hh
  simp only [rowCheck,key_div,key_read,key_state] at hh
  exact List.all_eq_true.mp hh r hm

#print axioms state_checked
end BB6.Agent8Raw54.Packed
