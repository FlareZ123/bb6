import Raw44PackedScan
import ZipAuditCore
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent35.Raw44Scan682
open BB6Coverage Agent31Pump PackedScan
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,true,2⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none
def repRule : RecRule := ⟨[true,true,true,false,false,false,false],[],[false,false,false,false,true,true,true],[true,true,false,true,true,true,true],7,11⟩
theorem repValid : repRule.Valid table := ⟨by intro L R; rfl, by intro L R; rfl⟩
inductive Macro where
  | recurse (r : RecRule)
  | stop (r : StopRule)
  | hole
  | repeated (n : Nat)
def decode : Nat → Macro
  | 0 => .recurse ⟨[true,true,true,false,false,true,true,true,false,false],[],[false,false,false,false,true,true,true,false,false,false],[true,true,true,true,true,false,true,true,true,true],10,14⟩
  | 1 => .recurse ⟨[false,true],[true],[false],[true],3,1⟩
  | 2 => .recurse ⟨[true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,false],[],[false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false],[true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true],16,20⟩
  | 3 => .recurse ⟨[true,true,true,true,true,true,true,true,true,false,false,false,false],[],[false,false,false,false,false,false,false,false,false,false,true,true,true],[true,true,false,true,true,true,true,true,true,true,true,true,true],13,17⟩
  | 4 => .recurse ⟨[true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false],[],[false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true],19,23⟩
  | 5 => .recurse ⟨[true,true,true,true,true,true,true,false,false,false,false],[],[false,false,false,false,false,false,false,false,true,true,true],[true,true,false,true,true,true,true,true,true,true,true],11,15⟩
  | 6 => .recurse ⟨[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false],[],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true],[true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],19,23⟩
  | 7 => .stop ⟨[false,false],[true,true,true],5⟩
  | 8 => .stop ⟨[true,true,true,true,true,true,false,false],[false,false,false,false,false,false,true,true,true],17⟩
  | 9 => .stop ⟨[true,true,true,false,false,false,true],[false,false,false,false,true,true,true,false],19⟩
  | 10 => .stop ⟨[true,true,true,false,false,true,true,true,false,true],[false,false,false,false,true,true,true,false,false,false,false],25⟩
  | 11 => .stop ⟨[true,true,true,true,true,true,true,true,true,true,true,true,false,false],[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true],29⟩
  | 12 => .hole
  | n+13 => .repeated (n+1)
def Macro.Valid : Macro → Prop
  | .recurse a => a.Valid table
  | .stop a => a.Valid table
  | .hole => True
  | .repeated _ => True
theorem decodeValid (i : Nat) : (decode i).Valid := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ 13 ≤ i := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · exact ⟨by intro L R; rfl, by intro L R; rfl⟩
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · trivial
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+13 := ⟨i-13,by omega⟩
    trivial

theorem repeat_ret (n r v k : Nat) (h : Returns table r v k) :
    Returns table (catFast 7 n r) (catFast 112 n v) (18*n+k) := by
  have H := RecRule.repeatReturns repValid (show repRule.z=[] by rfl) n h
  rw [cat_rep7 _ (by rfl),cat_rep7 _ (by rfl)] at H
  exact H

theorem repeat_hole (n r k : Nat) (h : Queries table r k) :
    Queries table (catFast 7 n r) (7*n+k) := by
  have H := RecRule.repeatQueries repValid (show repRule.z=[] by rfl) n h
  rw [cat_rep7 _ (by rfl)] at H
  exact H

theorem holeQuery (r : Nat) : Queries table (cat [true,true,true,false,true] r) 5 := by
  intro L
  have h := lift table 1 5 [false] [true,true,true,false,true] [true,false,true,true,true,true] [] 5
    (by intro L R; rfl) L r
  refine ⟨⟨5,cat [true,false,true,true,true,true] L,r⟩,?_,?_⟩
  · simpa only [cat,Bool.toNat_false,Nat.zero_add] using h
  · simp [PackedScan.read,cat,Nat.add_mul_mod_self_left]

inductive Result where
  | ret (cost value : Nat)
  | hole (cost : Nat)
  deriving DecidableEq, Repr

def addCost (k : Nat) : Result → Result
  | .ret n v => .ret (k+n) v
  | .hole n => .hole (k+n)

def extend (a : RecRule) : Result → Result
  | .ret n v => .ret (a.prep+n+a.post) (cat a.y v)
  | .hole n => .hole (a.prep+n)

def extendRep (n : Nat) : Result → Result
  | .ret k v => .ret (18*n+k) (catFast 112 n v)
  | .hole k => .hole (7*n+k)

def scan (r : Nat) : List Nat → Option Result
  | [] => none
  | a::as => match decode a with
    | .recurse rule => (strip rule.x r).bind fun R => (scan (cat rule.z R) as).map (extend rule)
    | .stop rule => if as.isEmpty then (strip rule.x r).map fun R => .ret rule.cost (cat rule.y R) else none
    | .hole => if as.isEmpty then (strip [true,true,true,false,true] r).map fun _ => .hole 5 else none
    | .repeated n => (stripFast 7 n r).bind fun R => (scan R as).map (extendRep n)

def ScanSound (r : Nat) : Result → Prop
  | .ret k v => Returns table r v k
  | .hole k => Queries table r k

theorem extend_sound {a : RecRule} (ha : a.Valid table) {R : Nat} {z : Result}
    (h : ScanSound (cat a.z R) z) : ScanSound (cat a.x R) (extend a z) := by
  cases z with
  | ret k v => exact RecRule.returns ha h
  | hole k => exact RecRule.queries ha h

theorem extendRep_sound (n R : Nat) (z : Result) (h : ScanSound R z) :
    ScanSound (catFast 7 n R) (extendRep n z) := by
  cases z with
  | ret k v => exact repeat_ret n R v k h
  | hole k => exact repeat_hole n R k h

theorem scan_sound (acts : List Nat) (r : Nat) (z : Result) (h : scan r acts = some z) : ScanSound r z := by
  induction acts generalizing r z with
  | nil => contradiction
  | cons a as ih =>
    have hv := decodeValid a
    cases hm : decode a with
    | recurse rule =>
      simp only [scan,hm] at h
      rw [hm] at hv
      cases hs : strip rule.x r with
      | none => simp [hs] at h
      | some R =>
        rw [hs] at h
        cases ht : scan (cat rule.z R) as with
        | none => simp [ht] at h
        | some u =>
          have he : extend rule u = z := by simpa [ht] using h
          rw [←he,strip_sound hs]
          exact extend_sound hv (ih _ _ ht)
    | stop rule =>
      simp only [scan,hm] at h
      rw [hm] at hv
      split at h
      · cases hs : strip rule.x r with
        | none => simp [hs] at h
        | some R =>
          have he : Result.ret rule.cost (cat rule.y R) = z := by simpa [hs] using h
          rw [←he,strip_sound hs]
          exact StopRule.returns hv R
      · contradiction
    | hole =>
      simp only [scan,hm] at h
      split at h
      · cases hs : strip [true,true,true,false,true] r with
        | none => simp [hs] at h
        | some R =>
          have he : Result.hole 5 = z := by simpa [hs] using h
          rw [←he,strip_sound hs]
          exact holeQuery R
      · contradiction
    | repeated n =>
      simp only [scan,hm] at h
      cases hs : stripFast 7 n r with
      | none => simp [hs] at h
      | some R =>
        rw [hs] at h
        cases ht : scan R as with
        | none => simp [ht] at h
        | some u =>
          have he : extendRep n u = z := by simpa [ht] using h
          rw [←he,stripFast_sound hs]
          exact extendRep_sound n R u (ih _ _ ht)

/-- A chunk of complete B-to-B scans, possibly ending at the missing F1 row. -/
def orbit (r : Nat) : List (List Nat) → Option Result
  | [] => some (.ret 0 r)
  | a::as => (scan r a).bind fun z => match z with
    | .ret n v => (orbit v as).map (addCost n)
    | .hole n => some (.hole n)

def OrbitSound (r : Nat) : Result → Prop
  | .ret k v => runP table k ⟨1,0,r⟩ = some ⟨1,0,v⟩
  | .hole k => ∃ c, runP table k ⟨1,0,r⟩ = some c ∧ PackedScan.read c = (5,true)

theorem orbit_sound (acts : List (List Nat)) (r : Nat) (z : Result) (h : orbit r acts = some z) : OrbitSound r z := by
  induction acts generalizing r z with
  | nil =>
    have he : Result.ret 0 r = z := Option.some.inj h
    rw [←he]; rfl
  | cons a as ih =>
    rw [orbit] at h
    cases hs : scan r a with
    | none => simp [hs] at h
    | some u =>
      have hv := scan_sound a r u hs
      rw [hs] at h
      cases u with
      | hole n =>
        have he : Result.hole n = z := Option.some.inj h
        rw [←he]
        exact hv 0
      | ret n v =>
        cases ht : orbit v as with
        | none => simp [ht] at h
        | some w =>
          have he : addCost n w = z := by simpa [ht] using h
          have hw := ih v w ht
          rw [←he]
          cases w with
          | ret k y => exact joinP (hv 0) hw
          | hole k =>
            obtain ⟨c,hc,hr⟩ := hw
            exact ⟨c,joinP (hv 0) hc,hr⟩

theorem entry : runP table 7 ⟨0,0,0⟩ = some ⟨1,0,14⟩ := by decide +kernel

/-- Exact packed query implies the original unpadded known-run query. -/
theorem known_query (n : Nat) (h : ∃ c, runP table n ⟨0,0,0⟩ = some c ∧ PackedScan.read c = (5,true)) :
    (BB6.Agent13BlankDelay.knownRun table n).map readSlot = some (5,true) := by
  obtain ⟨c,hc,hr⟩ := h
  have hp := pack_run table n ⟨0,[],[]⟩
  change runP table n ⟨0,0,0⟩ = (run0 table n ⟨0,[],[]⟩).map pack at hp
  rw [hc] at hp
  have hz := run_project table n Agent31Pump.start
  change (Agent50Zipper.zrun table n Agent31Pump.start).map project = run0 table n ⟨0,[],[]⟩ at hz
  rw [←hz] at hp
  rw [←Agent10ZipAudit.zipRead_eq]
  cases he : Agent50Zipper.zrun table n Agent31Pump.start with
  | none => simp [he] at hp
  | some t =>
    rw [he,Option.map_some,Option.map_some] at hp
    have ht : c = pack (project t) := Option.some.inj hp
    rw [ht,read_pack] at hr
    simpa [Agent10ZipAudit.zipRead,he,project] using hr

#print axioms orbit_sound
#print axioms known_query
end BB6Coverage.Agent35.Raw44Scan682
