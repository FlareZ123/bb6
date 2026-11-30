import WideBlock
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6WidePump
open BB6BlockFAR BB6WideBlock

/-- Block zipper at a boundary; `dir` chooses the side of the next block. -/
structure ZConfig where
  q : Q
  dir : Bool
  l : List Nat
  r : List Nat
  deriving DecidableEq, Repr

def ZConfig.toConfig (z : ZConfig) : BB6WideBlock.Config :=
  if z.dir then ⟨z.q,true,z.l,z.r⟩ else ⟨z.q,false,z.l.tail,z.l.headD 0::z.r⟩
def ZConfig.render (W : Nat) (z : ZConfig) : Prim := z.toConfig.render W
def ZConfig.blank : ZConfig := ⟨0,true,[],[]⟩
theorem render_blank (W : Nat) : ZConfig.blank.render W = primBlank := BB6WideBlock.render_blank W

def ZConfig.next (z : ZConfig) (o : Outcome) : ZConfig :=
  if z.dir then
    if o.kind = .right then ⟨o.q,true,o.a::z.l,z.r.tail⟩
    else ⟨o.q,false,z.l,o.a::z.r.tail⟩
  else
    if o.kind = .right then ⟨o.q,true,o.a::z.l.tail,z.r⟩
    else ⟨o.q,false,z.l.tail,o.a::z.r⟩

theorem ZConfig.next_toConfig (z : ZConfig) (o : Outcome) (hk : o.kind ≠ .query) :
    (z.next o).toConfig = z.toConfig.next o := by
  rcases z with ⟨q,d,l,r⟩
  cases d <;> cases he : o.kind <;> simp_all [ZConfig.next,ZConfig.toConfig,BB6WideBlock.Config.next]

def ZConfig.advance {M : Table} {W : Nat} (r : CheckedRow M W) (z : ZConfig) : Option (Nat × ZConfig) :=
  if r.data.matches z.toConfig && decide (r.data.out.kind ≠ .query) then
    some (r.data.out.steps,z.next r.data.out)
  else none

theorem ZConfig.advance_sound {M : Table} {W : Nat} (hW : 0 < W) (r : CheckedRow M W)
    (z : ZConfig) (k : Nat) (d : ZConfig) (h : z.advance r = some (k,d)) :
    run M k (z.render W) = some (d.render W) := by
  by_cases hm : r.data.matches z.toConfig = true
  · by_cases hk : r.data.out.kind = .query
    · simp [ZConfig.advance,hm,hk] at h
    · simp [ZConfig.advance,hm,hk] at h
      obtain ⟨rfl,rfl⟩ := h
      have ha : r.advance z.toConfig = some (r.data.out.steps,(z.next r.data.out).toConfig) := by
        simp [CheckedRow.advance,hm,hk,ZConfig.next_toConfig _ _ hk]
      exact r.advance_sound hW z.toConfig _ _ ha
  · simp [ZConfig.advance,hm] at h

def ZConfig.frame (z : ZConfig) (L R : List Nat) : ZConfig := ⟨z.q,z.dir,z.l++L,z.r++R⟩
def ZConfig.safe (z : ZConfig) (lf rf : Bool) : Bool :=
  if z.dir then !rf || !z.r.isEmpty else !lf || !z.l.isEmpty

def ZConfig.safeAdvance {M : Table} {W : Nat} (lf rf : Bool) (r : CheckedRow M W) (z : ZConfig) : Option (Nat × ZConfig) :=
  if z.safe lf rf then z.advance r else none

/-- Only the active side must be checked. A false guard permits implicit
zero padding, provided the corresponding external frame is empty. -/
theorem ZConfig.safeAdvance_frame {M : Table} {W : Nat} (lf rf : Bool) (r : CheckedRow M W)
    (z d : ZConfig) (k : Nat) (L R : List Nat)
    (hl : lf = false → L = []) (hr : rf = false → R = [])
    (h : z.safeAdvance lf rf r = some (k,d)) :
    (z.frame L R).advance r = some (k,d.frame L R) := by
  have hs : z.safe lf rf = true := by
    cases he : z.safe lf rf <;> simp_all [ZConfig.safeAdvance]
  have ha : z.advance r = some (k,d) := by simpa [ZConfig.safeAdvance,hs] using h
  have hm : (r.data.matches z.toConfig && decide (r.data.out.kind ≠ .query)) = true := by
    cases he : (r.data.matches z.toConfig && decide (r.data.out.kind ≠ .query)) <;>
      simp_all [ZConfig.advance]
  simp only [ZConfig.advance,hm,ite_true] at ha
  obtain ⟨rfl,rfl⟩ := Option.some.inj ha
  rcases z with ⟨q,dir,l,rr⟩
  cases dir
  · have hh : (l++L).headD 0 = l.headD 0 ∧ (l++L).tail = l.tail++L := by
      cases l with
      | nil =>
        have hlf : lf = false := by simpa [ZConfig.safe] using hs
        simp [hl hlf]
      | cons a l => exact ⟨rfl,rfl⟩
    have hmatch : r.data.matches ({q:=q,dir:=false,l:=l++L,r:=rr++R}:ZConfig).toConfig =
        r.data.matches ({q:=q,dir:=false,l:=l,r:=rr}:ZConfig).toConfig := by
      simp only [Row.matches,ZConfig.toConfig,Bool.false_eq_true,ite_false,List.headD_cons,hh.1]
    have hnext : ({q:=q,dir:=false,l:=l++L,r:=rr++R}:ZConfig).next r.data.out =
        (({q:=q,dir:=false,l:=l,r:=rr}:ZConfig).next r.data.out).frame L R := by
      by_cases he : r.data.out.kind = .right <;>
        simp [ZConfig.next,ZConfig.frame,he,hh.2]
    simp only [ZConfig.frame,ZConfig.advance,hmatch,hm,ite_true]
    rw [hnext]
    rfl
  · have hh : (rr++R).headD 0 = rr.headD 0 ∧ (rr++R).tail = rr.tail++R := by
      cases rr with
      | nil =>
        have hrf : rf = false := by simpa [ZConfig.safe] using hs
        simp [hr hrf]
      | cons a rr => exact ⟨rfl,rfl⟩
    have hmatch : r.data.matches ({q:=q,dir:=true,l:=l++L,r:=rr++R}:ZConfig).toConfig =
        r.data.matches ({q:=q,dir:=true,l:=l,r:=rr}:ZConfig).toConfig := by
      simp only [Row.matches,ZConfig.toConfig,ite_true,hh.1]
    have hnext : ({q:=q,dir:=true,l:=l++L,r:=rr++R}:ZConfig).next r.data.out =
        (({q:=q,dir:=true,l:=l,r:=rr}:ZConfig).next r.data.out).frame L R := by
      by_cases he : r.data.out.kind = .right <;>
        simp [ZConfig.next,ZConfig.frame,he,hh.2]
    simp only [ZConfig.frame,ZConfig.advance,hmatch,hm,ite_true]
    rw [hnext]
    rfl

def safeReplay {M : Table} {W : Nat} (lf rf : Bool) : List (CheckedRow M W) → ZConfig → Option (Nat × ZConfig)
  | [],z => some (0,z)
  | r::rs,z => do
    let (k,d) ← z.safeAdvance lf rf r
    let (t,e) ← safeReplay lf rf rs d
    some (k+t,e)

theorem safeReplay_sound {M : Table} {W : Nat} (hW : 0 < W) (lf rf : Bool)
    (rs : List (CheckedRow M W)) (z d : ZConfig) (k : Nat) (L R : List Nat)
    (hl : lf = false → L = []) (hr : rf = false → R = [])
    (h : safeReplay lf rf rs z = some (k,d)) :
    run M k ((z.frame L R).render W) = some ((d.frame L R).render W) := by
  induction rs generalizing z d k with
  | nil =>
    simp [safeReplay] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons r rs ih =>
    cases he : z.safeAdvance lf rf r with
    | none => simp [safeReplay,he] at h
    | some pair =>
      obtain ⟨s,e⟩ := pair
      cases ht : safeReplay lf rf rs e with
      | none => simp [safeReplay,he,ht] at h
      | some pair =>
        obtain ⟨t,f⟩ := pair
        simp [safeReplay,he,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        have hstep := ZConfig.advance_sound hW r _ _ _ (ZConfig.safeAdvance_frame lf rf r z e s L R hl hr he)
        rw [run_add,hstep]
        exact ih e f t ht

def rep (w : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => w ++ rep w n

theorem rep_snoc (w : List Nat) (n : Nat) : rep w n ++ w = w ++ rep w n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem rep_add (w : List Nat) (n m : Nat) : rep w (n+m) = rep w n ++ rep w m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add,rep,rep,ih,List.append_assoc]

theorem pump_right (M : Table) (W : Nat) (q : Q) (buf src dst : List Nat) (k : Nat)
    (h : ∀ L R, run M k (ZConfig.render W ⟨q,true,buf++L,src++R⟩) =
      some (ZConfig.render W ⟨q,true,buf++dst++L,R⟩))
    (n : Nat) (L R : List Nat) :
    run M (n*k) (ZConfig.render W ⟨q,true,buf++L,rep src n++R⟩) =
      some (ZConfig.render W ⟨q,true,buf++rep dst n++L,R⟩) := by
  induction n generalizing L with
  | zero => simp [rep,run]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*k) k,run_add]
    simp only [rep,List.append_assoc]
    rw [h L (rep src n++R)]
    simp only [Option.bind_some]
    have h' := ih (dst++L)
    simpa only [List.append_assoc,← List.append_assoc (rep dst n) dst L,rep_snoc dst n] using h'

theorem pump_left (M : Table) (W : Nat) (q : Q) (buf src dst : List Nat) (k : Nat)
    (h : ∀ L R, run M k (ZConfig.render W ⟨q,false,src++L,buf++R⟩) =
      some (ZConfig.render W ⟨q,false,L,buf++dst++R⟩))
    (n : Nat) (L R : List Nat) :
    run M (n*k) (ZConfig.render W ⟨q,false,rep src n++L,buf++R⟩) =
      some (ZConfig.render W ⟨q,false,L,buf++rep dst n++R⟩) := by
  induction n generalizing R with
  | zero => simp [rep,run]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*k) k,run_add]
    simp only [rep,List.append_assoc]
    rw [h (rep src n++L) R]
    simp only [Option.bind_some]
    have h' := ih (dst++R)
    simpa only [List.append_assoc,← List.append_assoc (rep dst n) dst R,rep_snoc dst n] using h'

theorem join (M : Table) (W s t : Nat) (a b c : ZConfig)
    (h : run M s (a.render W) = some (b.render W))
    (h' : run M t (b.render W) = some (c.render W)) :
    run M (s+t) (a.render W) = some (c.render W) := by rw [run_add,h]; exact h'

theorem prefix_some (M : Table) (c d : Prim) (n k : Nat) (hn : n ≤ k)
    (h : run M k c = some d) : ∃ e, run M n c = some e := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  rw [ht,run_add] at h
  cases he : run M n c with
  | none => simp [he] at h
  | some e => exact ⟨e,rfl⟩

#print axioms ZConfig.advance_sound
#print axioms safeReplay_sound
#print axioms pump_right
#print axioms pump_left
#print axioms prefix_some
end BB6WidePump
