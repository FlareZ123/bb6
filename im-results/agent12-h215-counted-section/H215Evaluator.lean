import H215Cert
namespace H215.Compressed
open Q

-- Untrusted optimizations: every candidate word and macro is checked.
def pack : Word → Word
  | [] => []
  | s::xs =>
    let ys := pack xs
    if s.len=0 then ys else
      match ys with
      | [] => if matchSeg s zeroSeg s.len then [] else [s]
      | t::ts =>
        if matchSeg (shift s s.len) t t.len then
          {s with len := s.len+t.len}::ts
        else
          let p := period t
          let u : Seg := ⟨t.word,(t.phase+p-s.len%p)%p,s.len+t.len⟩
          if matchSeg s u s.len then u::ts else s::ys

def packSafe (t : Word) : Word :=
  let u := pack t
  if same t u then u else t
theorem packSafe_sound (t : Word) : read (packSafe t) = read t := by
  change read (if same t (pack t) then pack t else t) = read t
  by_cases h : same t (pack t) = true
  · rw [ite_eq_left h]; exact (same_sound h).symm
  · rw [ite_eq_right h]

def compact (c : Cfg) : Cfg := {c with l:=packSafe c.l,r:=packSafe c.r}
theorem compact_sound (c : Cfg) : sem (compact c) = sem c := by
  simp only [compact,sem,packSafe_sound]

def countBits (p : Seg) : Word → Nat → Nat
  | [],a =>
    a + ((List.range (period p)).find? (fun i => value p (a+i))).getD 0
  | s::xs,a =>
    let z := min s.len (period p * period s)
    match (List.range z).find? (fun i => !(value p (a+i) == value s i)) with
    | some i => a+i
    | none => countBits p xs (a+s.len)

def count (w : List Bool) (t : Word) (off : Nat := 0) : Nat :=
  countBits ⟨w,0,0⟩ (drop t off) 0 / w.length

abbrev Choice := Op × Word × Word

def choose (c : Cfg) : Option Choice :=
  let L := c.l
  let R := c.r
  match c.q,c.b with
  | B,true =>
    let k := count wp L
    let j := count wj L (2*k)
    let a := count wv R
    if j>0 && !(read R (2*a)) then
      some (.bDrain k a j,drop L (2*k+3*j),drop R (2*a+1))
    else if k≥2 && !(read L (2*k)) && !(read L (2*k+1)) &&
        count wk R > 0 then
      some (.defect (k%2) 0 (k/2),drop L (2*k+2),drop R 1)
    else if k>0 then some (.bSweep k,drop L (2*k),R) else none
  | C,false =>
    let k := count wv L
    let j := count wj L (2*k)
    if j>0 then some (.c0Drain k j,drop L (2*k+3*j),R) else none
  | C,true =>
    let k := count wv L
    let j := count wj L (2*k)
    let a := count wv R
    if j>0 && a>0 && !(read R (2*a)) then
      some (.c1Drain k (a-1) j,drop L (2*k+3*j),drop R (2*a+1))
    else if read R 0 then
      let k := count wp R 1
      if k>0 then some (.cSweep k,L,drop R (2*k+1)) else none
    else none
  | D,false =>
    let k := count wv L
    let j := count wj L (2*k)
    let a := count wp R
    if j>0 && !(read R (2*a)) && !(read R (2*a+1)) then
      some (.d0Drain k a j,drop L (2*k+3*j),drop R (2*a+2))
    else if k>0 then some (.dSweep k,drop L (2*k),R) else none
  | A,false =>
    if read L 0 && read L 1 then
      let k := count wp L 2
      let j := count wo L (2+2*k)
      let m := (k-3)/9
      let i := (k-9)/6
      let r := count wv R
      if k≥3 && (k-3)%9==0 && j==6*m+1 &&
        same (drop L (2+2*k+j)) (push [false,true,false,false,true] 1 []) &&
        same R (co 1 []) then
        some (.critical m,[],[])
      else if k≥9 && (k-9)%6==0 && j==3*i+1 &&
        same (drop L (2+2*k+j)) [] && r≥2 then
        some (.nested i (r/2) (r%2),[],drop R (2*r))
      else
        let j := count ws R
        if j>0 then some (.aSweep j,drop L 2,drop R (6*j)) else none
    else none
  | _,_ => none

def rawAdvance (c : Cfg) : Option (Nat × Cfg) :=
  (raw c).map (fun d => (1,compact d))

theorem rawAdvance_sound {c d : Cfg} {n : Nat}
    (h : rawAdvance c = some (n,d)) :
    run n (sem c) = some (sem d) := by
  unfold rawAdvance at h
  cases hraw : raw c with
  | none => simp [hraw] at h
  | some e =>
    simp only [hraw,Option.map,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨hn,hd⟩
    rw [← hn,← hd,compact_sound]
    have hs := raw_sound c
    rw [hraw] at hs
    change some (sem e) = step (sem c) at hs
    simp [run,← hs]

def advance (c : Cfg) : Option (Nat × Cfg) :=
  match choose c with
  | none => rawAdvance c
  | some (op,l,r) =>
    match applySpec c (spec op l r) with
    | none => rawAdvance c
    | some (n,d) => if n>0 then some (n,compact d) else rawAdvance c

theorem advance_sound {c d : Cfg} {n : Nat} (h : advance c = some (n,d)) :
    run n (sem c) = some (sem d) := by
  unfold advance at h
  cases hc : choose c with
  | none =>
    rw [hc] at h
    exact rawAdvance_sound h
  | some ch =>
    rcases ch with ⟨op,l,r⟩
    rw [hc] at h
    cases ha : applySpec c (spec op l r) with
    | none => simp only [ha] at h; exact rawAdvance_sound h
    | some pair =>
      rcases pair with ⟨k,e⟩
      simp only [ha] at h
      split at h
      · have he := Option.some.inj h
        cases he
        rw [compact_sound]
        exact apply_sound ha
      · exact rawAdvance_sound h

def seed : Cfg := ⟨A,false,[],[]⟩
theorem seed_sem : sem seed = A0 blank blank := rfl

def edge (c : Cfg) : Bool :=
  decide (c.q=A) && !c.b && same c.r (co 1 [])

structure Cursor where
  time : Nat
  sections : Nat
  cfg : Cfg
deriving Repr, DecidableEq

def cursorSeed : Cursor := ⟨0,0,seed⟩

def advanceCursor (c : Cursor) : Option Cursor :=
  (advance c.cfg).map (fun (n,d) =>
    ⟨c.time+n,c.sections+(if edge d then 1 else 0),d⟩)

def walk : Nat → Cursor → Option Cursor
  | 0,c => some c
  | n+1,c => (advanceCursor c).bind (walk n)

theorem advanceCursor_sound {c d : Cursor} (h : advanceCursor c = some d) :
    ∃ n, d.time=c.time+n ∧ run n (sem c.cfg)=some (sem d.cfg) := by
  unfold advanceCursor at h
  cases ha : advance c.cfg with
  | none => simp [ha] at h
  | some pair =>
    rcases pair with ⟨n,e⟩
    simp only [ha,Option.map,Option.some.injEq] at h
    rw [← h]
    exact ⟨n,rfl,advance_sound ha⟩

theorem walk_sound {fuel : Nat} {c d : Cursor} (h : walk fuel c = some d) :
    ∃ n, d.time=c.time+n ∧ run n (sem c.cfg)=some (sem d.cfg) := by
  induction fuel generalizing c d with
  | zero =>
    simp only [walk,Option.some.injEq] at h
    subst d
    exact ⟨0,by simp,rfl⟩
  | succ fuel ih =>
    simp only [walk] at h
    cases ha : advanceCursor c with
    | none => simp [ha] at h
    | some e =>
      simp only [ha,Option.bind] at h
      obtain ⟨n,hn,hs⟩ := advanceCursor_sound ha
      obtain ⟨m,hm,ht⟩ := ih h
      exact ⟨n+m,by omega,chain hs ht⟩

theorem walk_seed_sound {fuel : Nat} {d : Cursor}
    (h : walk fuel cursorSeed = some d) :
    run d.time (A0 blank blank) = some (sem d.cfg) := by
  obtain ⟨n,hn,hs⟩ := walk_sound h
  change d.time=0+n at hn
  rw [hn,Nat.zero_add]
  exact hs

#print axioms advance_sound
#print axioms walk_seed_sound
end H215.Compressed
