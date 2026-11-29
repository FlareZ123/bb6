import Raw56LEPackedZipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RC23125
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent11Raw56.Packed

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

inductive Kind where | left | right4 | right3 | erase | fill
  deriving DecidableEq, Repr
structure Spec where
  q : Fin 6
  lp : List Bool
  rp : List Bool
  li : List Bool
  ri : List Bool
  lo : List Bool
  ro : List Bool
  k : Nat

def spec : Kind → Spec
  | .left => ⟨2,[false,true],[false],[true,true,true,false],[],[],[false,true,true,true],8⟩
  | .right4 => ⟨2,[true],[],[],[true,true,false,true],[true,false,true,true],[],6⟩
  | .right3 => ⟨2,[true],[],[],[true,true,true],[false,true,true],[],3⟩
  | .erase => ⟨4,[],[],[true],[],[],[false],1⟩
  | .fill => ⟨3,[],[],[false],[],[],[true],1⟩

theorem one (a : Kind) (L R : List Bool) :
    run0 p (spec a).k ⟨(spec a).q,(spec a).lp++(spec a).li++L,(spec a).rp++(spec a).ri++R⟩ =
      some ⟨(spec a).q,(spec a).lp++(spec a).lo++L,(spec a).rp++(spec a).ro++R⟩ := by
  cases a <;> rfl

theorem rep_add (W : List Bool) (n m : Nat) : rep W (n+m) = rep W n ++ rep W m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

theorem rep_snoc (W : List Bool) (n : Nat) : rep W (n+1) = rep W n ++ W := by
  rw [rep_add]; simp [rep]
theorem rep_nil (n : Nat) : rep [] n = [] := by induction n <;> simp [rep, *]

theorem sweep (a : Kind) (n : Nat) (L R : List Bool) :
    run0 p ((spec a).k*n) ⟨(spec a).q,(spec a).lp++rep (spec a).li n++L,(spec a).rp++rep (spec a).ri n++R⟩ =
      some ⟨(spec a).q,(spec a).lp++rep (spec a).lo n++L,(spec a).rp++rep (spec a).ro n++R⟩ := by
  induction n generalizing L R with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h0 := one a (rep (spec a).li n++L) (rep (spec a).ri n++R)
    cases a <;> simp only [spec,rep,rep_nil,List.nil_append,List.append_nil,List.append_assoc] at h0 ih ⊢
    case left =>
      have h := join0 h0 (ih L ([false,true,true,true]++R))
      rw [Nat.mul_succ, Nat.add_comm (8*n)]
      rw [← List.append_assoc (rep [false,true,true,true] n), ← rep_snoc] at h
      simpa only [rep,List.append_assoc] using h
    case right4 =>
      have h := join0 h0 (ih ([true,false,true,true]++L) R)
      rw [Nat.mul_succ, Nat.add_comm (6*n)]
      rw [← List.append_assoc (rep [true,false,true,true] n), ← rep_snoc] at h
      simpa only [rep,List.append_assoc] using h
    case right3 =>
      have h := join0 h0 (ih ([false,true,true]++L) R)
      rw [Nat.mul_succ, Nat.add_comm (3*n)]
      rw [← List.append_assoc (rep [false,true,true] n), ← rep_snoc] at h
      simpa only [rep,List.append_assoc] using h
    case erase =>
      have h := join0 h0 (ih L (false::R))
      rw [Nat.mul_succ, Nat.add_comm (1*n)]
      change _ = some (⟨4,L,[false] ++ (rep [false] n ++ R)⟩ : Z0)
      change _ = some (⟨4,L,rep [false] n ++ ([false]++R)⟩ : Z0) at h
      rw [← List.append_assoc (rep [false] n) [false] R,←rep_snoc] at h
      simpa only [rep,List.append_assoc] using h
    case fill =>
      have h := join0 h0 (ih L (true::R))
      rw [Nat.mul_succ, Nat.add_comm (1*n)]
      change _ = some (⟨3,L,[true] ++ (rep [true] n ++ R)⟩ : Z0)
      change _ = some (⟨3,L,rep [true] n ++ ([true]++R)⟩ : Z0) at h
      rw [← List.append_assoc (rep [true] n) [true] R,←rep_snoc] at h
      simpa only [rep,List.append_assoc] using h

/-- Prefix packing into a sentinel-encoded positive integer. -/
def pre : List Bool → Nat → Nat
  | [],x => x
  | b::bs,x => push b (pre bs x)

theorem pre_pos (w : List Bool) (x : Nat) (hx : 0<x) : 0<pre w x := by
  induction w with
  | nil => exact hx
  | cons b bs ih => simp only [pre,push]; omega

theorem enc_append (w l : List Bool) : enc (w++l) = pre w (enc l) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,enc,pre,push,ih]

theorem prefix_split (w l : List Bool) (x : Nat) (hx : 0<x) (h : enc l = pre w x) :
    ∃ L, l = w++L ∧ enc L = x := by
  induction w generalizing l with
  | nil => exact ⟨l,rfl,h⟩
  | cons b bs ih =>
    have hp := pre_pos bs x hx
    cases l with
    | nil => simp only [enc,pre,push] at h; omega
    | cons c cs =>
      simp only [enc,pre,push] at h
      have he : c = b := by cases c <;> cases b <;> simp [Bool.toNat] at h ⊢ <;> omega
      subst c
      have ht : enc cs = pre bs x := by omega
      obtain ⟨L,hL,hxL⟩ := ih cs ht
      exact ⟨L,by rw [hL]; rfl,hxL⟩

def strip (w : List Bool) (v : Nat) : Option Nat :=
  let x := v / 2^w.length
  if 0<x ∧ v = pre w x then some x else none

theorem strip_sound (w l : List Bool) (x : Nat) (h : strip w (enc l) = some x) :
    ∃ L, l = w++L ∧ enc L = x := by
  let k := enc l / 2^w.length
  change (if 0<k ∧ enc l = pre w k then some k else none) = some x at h
  by_cases hk : 0<k ∧ enc l = pre w k
  · rw [if_pos hk] at h
    have he := Option.some.inj h
    subst x
    exact prefix_split w l _ hk.1 hk.2
  · rw [if_neg hk] at h; contradiction

def applySweep (a : Kind) (n : Nat) (z : PZ) : Option PZ :=
  let s := spec a
  if z.q = s.q then
    match strip (s.lp++rep s.li n) z.l,strip (s.rp++rep s.ri n) z.r with
    | some L,some R => some ⟨s.q,pre (s.lp++rep s.lo n) L,pre (s.rp++rep s.ro n) R⟩
    | _,_ => none
  else none

theorem applySweep_sound (a : Kind) (n : Nat) (z : Z0) (y : PZ)
    (h : applySweep a n (pack z) = some y) : prun p ((spec a).k*n) (pack z) = some y := by
  by_cases hq : z.q = (spec a).q
  · have hqp : (pack z).q = (spec a).q := hq
    unfold applySweep at h
    dsimp only at h
    rw [if_pos hqp] at h
    simp only [pack] at h
    cases hl : strip ((spec a).lp++rep (spec a).li n) (enc z.l) with
    | none => simp [hl] at h
    | some l =>
      cases hr : strip ((spec a).rp++rep (spec a).ri n) (enc z.r) with
      | none => simp [hl,hr] at h
      | some r =>
        rw [hl,hr] at h
        have hy := Option.some.inj h
        subst y
        obtain ⟨L,hL,hencL⟩ := strip_sound _ _ _ hl
        obtain ⟨R,hR,hencR⟩ := strip_sound _ _ _ hr
        have hz : z = ⟨(spec a).q,(spec a).lp++rep (spec a).li n++L,(spec a).rp++rep (spec a).ri n++R⟩ := by
          cases z; simp only [Z0.mk.injEq]; exact ⟨hq,hL,hR⟩
        rw [pack_run,hz,sweep]
        simp only [Option.map_some,pack,enc_append,hencL,hencR]
  · have hqp : ¬ (pack z).q = (spec a).q := hq
    simp [applySweep,hqp] at h

def dec (n : Nat) : List Bool :=
  if n≤1 then [] else (n%2==1)::dec (n/2)
termination_by n
decreasing_by omega

theorem enc_dec (n : Nat) (hn : 0<n) : enc (dec n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [dec]
    by_cases h : n≤1
    · rw [if_pos h]; change 1=n; omega
    · rw [if_neg h]
      rw [enc,ih (n/2) (by omega) (by omega)]
      by_cases hb : n%2=1
      · simp [hb,Bool.toNat]; omega
      · simp [hb,Bool.toNat]; omega

def unpack (z : PZ) : Z0 := ⟨z.q,dec z.l,dec z.r⟩
theorem pack_unpack (z : PZ) (hl : 0<z.l) (hr : 0<z.r) : pack (unpack z) = z := by
  cases z; simp [pack,unpack,enc_dec,hl,hr]

inductive Cmd where | raw (n : Nat) | sweep (a : Kind) (n : Nat)
  deriving DecidableEq, Repr

def execute (c : Cmd) (z : PZ) : Option (Nat × PZ) :=
  match c with
  | .raw n => (prun p n z).map (fun w => (n,w))
  | .sweep a n => (applySweep a n z).map (fun w => ((spec a).k*n,w))

theorem execute_sound (c : Cmd) (z : Z0) (t : Nat) (w : PZ) (h : execute c (pack z) = some (t,w)) :
    prun p t (pack z) = some w := by
  cases c with
  | raw n =>
    simp only [execute] at h
    cases he : prun p n (pack z) with
    | none => simp [he] at h
    | some v =>
      simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact he
  | sweep a n =>
    simp only [execute] at h
    cases he : applySweep a n (pack z) with
    | none => simp [he] at h
    | some v =>
      simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact applySweep_sound a n z v he

def replay : List Cmd → PZ → Option (Nat × PZ)
  | [],z => some (0,z)
  | c::cs,z => do
    let (t,w) ← execute c z
    let (u,v) ← replay cs w
    some (t+u,v)

theorem replay_sound (cs : List Cmd) (z : Z0) (t : Nat) (w : PZ) (h : replay cs (pack z) = some (t,w)) :
    prun p t (pack z) = some w := by
  induction cs generalizing z t w with
  | nil =>
    simp only [replay,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons c cs ih =>
    cases he : execute c (pack z) with
    | none => simp [replay,he] at h
    | some a =>
      obtain ⟨k,v⟩ := a
      have hp := execute_sound c z k v he
      rw [pack_run] at hp
      cases hs : run0 p k z with
      | none => simp [hs] at hp
      | some y =>
        have hv : pack y = v := by simpa [hs] using hp
        subst v
        cases hr : replay cs (pack y) with
        | none => simp [replay,he,hr] at h
        | some b =>
          obtain ⟨u,x⟩ := b
          simp [replay,he,hr] at h
          obtain ⟨rfl,rfl⟩ := h
          exact pjoin (execute_sound c z k (pack y) he) (ih y u x hr)

theorem replay_packed (cs : List Cmd) (z : PZ) (t : Nat) (w : PZ) (hl : 0<z.l) (hr : 0<z.r)
    (h : replay cs z = some (t,w)) : prun p t z = some w := by
  have hp := pack_unpack z hl hr
  have h' : replay cs (pack (unpack z)) = some (t,w) := by rw [hp]; exact h
  have hres := replay_sound cs (unpack z) t w h'
  simpa only [hp] using hres

#print axioms sweep
#print axioms replay_packed
end BB6.Agent11Raw56.LE1RC23125
