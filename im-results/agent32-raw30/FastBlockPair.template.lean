-- Replace WIDTH with the concrete width 6 or 9. Generated modules use the
-- repository's BlockMacro specialization and source transport.
import BlockFARBridgeWIDTH
import MaskMap
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32FastBlockPairWIDTH
open BB6BlockFARWIDTH BB6.Agent32MaskBiDFA

abbrev Edge := Nat × Sym
abbrev Edges := Array (List Edge)
def atEdge (E : Edges) (s : Nat) : List Edge := E[s]?.getD []

/-- All successive stack abstractions must be represented by actual stored
    edges. The zero edge handles implicit blank padding. -/
def StackOK (E : Edges) : List Sym → Nat → Prop
  | [], s => s = 0
  | a::xs, s => ∃ p, StackOK E xs p ∧ (p,a) ∈ atEdge E s

theorem pop (E : Edges) (hz : (0,Sym.zero) ∈ atEdge E 0)
    (xs : List Sym) (s : Nat) (h : StackOK E xs s) :
    ∃ p, StackOK E xs.tail p ∧ (p,xs.headD Sym.zero) ∈ atEdge E s := by
  cases xs with
  | nil =>
    change s = 0 at h
    subst s
    exact ⟨0,rfl,hz⟩
  | cons a xs => exact h

structure Key where
  q : Q
  dir : Bool
  a : Sym
  r : Nat
  deriving DecidableEq

structure Row where
  key : Key
  dest : Nat

structure Cert where
  left : Edges
  right : Edges
  rows : Array (Map Row)

def Cert.atRow (C : Cert) (l : Nat) : Map Row := C.rows[l]?.getD .empty

/-- The arithmetic index is merely a lookup hint: the stored key is checked
    for exact equality. No injectivity of the encoding is trusted. -/
def keyCode (k : Key) : Nat :=
  ((2*k.q.val+k.dir.toNat)*2^WIDTH + k.a.code) + (12*2^WIDTH)*k.r

def Cert.has (C : Cert) (l : Nat) (k : Key) : Bool :=
  decide (l < C.rows.size) &&
    (match (C.atRow l).lookup (keyCode k) with
    | none => false
    | some row => decide (row.key = k))

def Cert.rowCheck (C : Cert) (M : Table) (l : Nat) (row : Row) : Bool :=
  match blockExit M row.key.q row.key.dir row.key.a with
  | none => false
  | some e =>
    if e.dir then
      decide ((l,e.w) ∈ atEdge C.left row.dest) &&
      (atEdge C.right row.key.r).all (fun p => C.has row.dest ⟨e.q,true,p.2,p.1⟩)
    else
      decide ((row.key.r,e.w) ∈ atEdge C.right row.dest) &&
      (atEdge C.left l).all (fun p => C.has p.1 ⟨e.q,false,p.2,row.dest⟩)

def Cert.rowsAt (C : Cert) (M : Table) (l : Nat) : Bool :=
  (C.atRow l).all (fun _ row => C.rowCheck M l row)

def Cert.rowsCheck (C : Cert) (M : Table) : Bool :=
  (List.range C.rows.size).all (C.rowsAt M)

def Cert.Invariant (C : Cert) (c : BlockConfig) : Prop :=
  ∃ l r, StackOK C.left c.l l ∧ StackOK C.right c.r.tail r ∧
    C.has l ⟨c.q,c.dir,c.r.headD Sym.zero,r⟩ = true

theorem Cert.closed (C : Cert) (M : Table)
    (hL : (0,Sym.zero) ∈ atEdge C.left 0)
    (hR : (0,Sym.zero) ∈ atEdge C.right 0)
    (hRows : C.rowsCheck M = true) (c : BlockConfig) (hc : C.Invariant c) :
    ∃ e, blockExit M c.q c.dir (c.r.headD Sym.zero) = some e ∧
      C.Invariant (c.next e.q e.dir e.w) := by
  obtain ⟨l,r,hl,hr,hhas⟩ := hc
  let k : Key := ⟨c.q,c.dir,c.r.headD Sym.zero,r⟩
  change (decide (l < C.rows.size) &&
    (match (C.atRow l).lookup (keyCode k) with
      | none => false
      | some row => decide (row.key = k))) = true at hhas
  have hi : l < C.rows.size := of_decide_eq_true (Bool.and_eq_true.mp hhas).1
  have hh := (Bool.and_eq_true.mp hhas).2
  cases hrow : (C.atRow l).lookup (keyCode k) with
  | none => simp [hrow] at hh
  | some row =>
    have hrowkey : row.key = ⟨c.q,c.dir,c.r.headD Sym.zero,r⟩ := by
      exact of_decide_eq_true (by simpa only [hrow,k] using hh)
    have hrowset : (C.atRow l).all (fun _ row => C.rowCheck M l row) = true :=
      List.all_eq_true.mp hRows l (List.mem_range.mpr hi)
    have H := Map.all_sound hrowset hrow
    unfold Cert.rowCheck at H
    rw [hrowkey] at H
    simp only at H
    cases he : blockExit M c.q c.dir (c.r.headD Sym.zero) with
    | none => rw [he] at H; contradiction
    | some e =>
      refine ⟨e,rfl,?_⟩
      rw [he] at H
      cases hd : e.dir with
      | true =>
        simp only [hd,ite_true,Bool.and_eq_true,decide_eq_true_eq] at H
        obtain ⟨p,hp,hedge⟩ := pop C.right hR c.r.tail r hr
        have hnext := List.all_eq_true.mp H.2 (p,c.r.tail.headD Sym.zero) hedge
        refine ⟨row.dest,p,?_,?_,?_⟩
        · change StackOK C.left (e.w::c.l) row.dest
          exact ⟨l,hl,H.1⟩
        · simpa [BlockConfig.next,hd] using hp
        · simpa [BlockConfig.next,hd] using hnext
      | false =>
        simp only [hd,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at H
        obtain ⟨p,hp,hedge⟩ := pop C.left hL c.l l hl
        have hnext := List.all_eq_true.mp H.2 (p,c.l.headD Sym.zero) hedge
        refine ⟨p,row.dest,?_,?_,?_⟩
        · simpa [BlockConfig.next,hd] using hp
        · change StackOK C.right (e.w::c.r.tail) row.dest
          exact ⟨r,hr,H.1⟩
        · simpa [BlockConfig.next,hd] using hnext

theorem Cert.forever_from_entry (C : Cert) (M : Table)
    (hL : (0,Sym.zero) ∈ atEdge C.left 0)
    (hR : (0,Sym.zero) ∈ atEdge C.right 0)
    (hRows : C.rowsCheck M = true)
    (c : BlockConfig) (hc : C.Invariant c)
    (t : Nat) (hEntry : run M t primBlank = some c.render) :
    ∀ n, ∃ d, run M n primBlank = some d := by
  intro n
  by_cases h : t ≤ n
  · obtain ⟨d,hd⟩ := forever_of_invariant M C.Invariant
      (C.closed M hL hR hRows) c hc (n-t)
    refine ⟨d,?_⟩
    rw [show n=t+(n-t) by omega,run_add,hEntry]
    exact hd
  · have he := hEntry
    rw [show t=n+(t-n) by omega,run_add] at he
    cases hn : run M n primBlank with
    | none => simp [hn] at he
    | some d => exact ⟨d,rfl⟩

#print axioms Cert.closed
#print axioms Cert.forever_from_entry
end BB6.Agent32FastBlockPairWIDTH
