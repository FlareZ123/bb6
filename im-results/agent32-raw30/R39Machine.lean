import Raw30OneREOneLAR39Macro
import R39SymbolicSound
namespace BB6.Agent32R39Machine
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45Pad
open BB6.Agent32Raw30OneREOneLAR39Macro BB6.Agent30R39RepeatFeed BB6.Agent32R39SymbolicSound
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

abbrev table := BB6.Agent32Raw30OneREOneLAR39Macro.table

def tr (back : Bool) : Trans := if back then transT else transC
def enc (w : List Bool) : Word := w.map (fun b => if b then 1 else 0)
def scanCfg (back : Bool) (opp scanned : List Bool) : Z0 :=
  if back then sect .T scanned opp else sect .C opp scanned

theorem feed_append_eq (t : Trans) (q : Nat) (x y : Word) :
    feed t q (x++y) = (do
      let (r,u,a) ← feed t q x
      let (s,v,b) ← feed t r y
      pure (s,u++v,a+b)) := by
  induction x generalizing q with
  | nil =>
    cases h : feed t q y with
    | none => simp [feed,h]
    | some res => obtain ⟨r,u,a⟩ := res; simp [feed,h]
  | cons z x ih =>
    simp only [List.cons_append,feed]
    cases ht : t q z with
    | none => simp [ht]
    | some res =>
      obtain ⟨q',w,c⟩ := res
      simp only [ht,Option.bind_some,ih]
      cases hx : feed t q' x with
      | none => simp [hx]
      | some res' =>
        obtain ⟨r,u,a⟩ := res'
        try simp only [hx,Option.bind_some]
        cases hy : feed t r y with
        | none => simp [hx,hy]
        | some res'' =>
          obtain ⟨s,v,b⟩ := res''
          simp [hx,hy,List.append_assoc,Nat.add_assoc]

theorem copy_after (back : Bool) (w : List Bool) :
    feed (tr back) 1 (enc w) = some (1,enc w,0) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases back <;> cases b <;> simp [enc,feed,tr,transC,transT,common] at ih ⊢ <;> simp [ih]

theorem copy_before (back : Bool) (w : List Bool) :
    feed (tr back) 0 (enc w) = some (0,enc w,0) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases back <;> cases b <;> simp [enc,feed,tr,transC,transT,common] at ih ⊢ <;> simp [ih]

def ScanClaim (back : Bool) (w : List Bool) : Prop :=
  ∀ L out n, feed (tr back) 2 (enc w) = some (1,out,n) →
    ∃ a b : List Bool, out = enc a ++ [2] ++ enc b ∧
      Reach table n (scanCfg back L w) (scanCfg (!back) b (a.reverse++L))

theorem cont (back : Bool) (p v w : List Bool) (c : Nat)
    (hp : feed (tr back) 2 (enc p) = some (2,enc v,c))
    (hstep : ∀ L R, Reach table c (scanCfg back L (p++R)) (scanCfg back (v.reverse++L) R))
    (ih : ScanClaim back w) : ScanClaim back (p++w) := by
  intro L out n h
  rw [show enc (p++w)=enc p++enc w by simp [enc],feed_append_eq,hp] at h
  cases ht : feed (tr back) 2 (enc w) with
  | none => simp [ht] at h
  | some res =>
    obtain ⟨q,o,d⟩ := res
    simp [ht] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    obtain ⟨a,b,ho,hr⟩ := ih (v.reverse++L) o d ht
    refine ⟨v++a,b,?_,?_⟩
    · simp [enc,ho,List.append_assoc]
    · simpa only [List.reverse_append,List.append_assoc] using joinR (hstep L w) hr

theorem term (back : Bool) (p a b w : List Bool) (c : Nat)
    (hp : feed (tr back) 2 (enc p) = some (1,enc a++[2]++enc b,c))
    (hstep : ∀ L R, Reach table c (scanCfg back L (p++R)) (scanCfg (!back) (b++R) (a.reverse++L))) :
    ScanClaim back (p++w) := by
  intro L out n h
  rw [show enc (p++w)=enc p++enc w by simp [enc],feed_append_eq,hp] at h
  simp at h
  rw [copy_after] at h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨a,b++w,by simp [enc,List.append_assoc],hstep L w⟩

theorem scanC : ∀ w : List Bool, ScanClaim false w
  | true::true::w => cont false [true,true] [true,true] w 2 rfl
      (fun L R => exactReach rfl) (scanC w)
  | false::false::true::w => cont false [false,false,true] [true,true,true] w 5 rfl
      (fun L R => exactReach rfl) (scanC w)
  | false::true::true::w => cont false [false,true,true] [false,false,true] w 3 rfl
      (fun L R => exactReach rfl) (scanC w)
  | false::true::false::true::w => cont false [false,true,false,true] [true,true,true,true] w 10 rfl
      (fun L R => exactReach rfl) (scanC w)
  | false::true::false::false::w => term false [false,true,false,false] [true,true] [true] w 10 rfl
      (fun L R => exactReach rfl)
  | true::false::w => term false [true,false] [] [true] w 2 rfl
      (fun L R => exactReach rfl)
  | false::false::false::w => term false [false,false,false] [true] [true] w 5 rfl
      (fun L R => exactReach rfl)
  | [] | [false] | [true] | [false,false] | [false,true] | [false,true,false] => by
      intro L out n h
      simp [feed,enc,tr,transC,transT,common] at h

theorem scanT : ∀ w : List Bool, ScanClaim true w
  | true::true::w => cont true [true,true] [true,false] w 6 rfl
      (fun L R => exactReach rfl) (scanT w)
  | false::false::true::w => cont true [false,false,true] [true,true,false] w 11 rfl
      (fun L R => exactReach rfl) (scanT w)
  | false::true::true::true::w => cont true [false,true,true,true] [false,true,true,false] w 4 rfl
      (fun L R => exactReach rfl) (scanT w)
  | true::false::w => term true [true,false] [true] [true,true] w 8 rfl
      (fun L R => exactReach rfl)
  | false::false::false::w => term true [false,false,false] [true,true] [true,true] w 13 rfl
      (fun L R => exactReach rfl)
  | false::true::true::false::w => term true [false,true,true,false] [false,true,true] [true,true] w 6 rfl
      (fun L R => exactReach rfl)
  | [] | [false] | [true] | [false,false] | [false,true] | [false,true,true] |
    false::true::false::_ => by
      intro L out n h
      simp [feed,enc,tr,transC,transT,common] at h

theorem scan_sound (back : Bool) (w : List Bool) : ScanClaim back w := by
  cases back
  · exact scanC w
  · exact scanT w

#print axioms scan_sound

@[simp] theorem enc_append (a b : List Bool) : enc (a++b) = enc a++enc b := by simp [enc]
@[simp] theorem enc_reverse (a : List Bool) : enc a.reverse = (enc a).reverse := by simp [enc]
@[simp] theorem enc_zeros (n : Nat) : enc (List.replicate n false) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,enc] at ih ⊢
@[simp] theorem enc_ones (n : Nat) : enc (List.replicate n true) = List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,enc] at ih ⊢

def WordRep (w : Word) (opp scanned : List Bool) : Prop :=
  w = enc opp.reverse ++ [2] ++ enc scanned

theorem wordRev {w : Word} {L R : List Bool} (h : WordRep w L R) :
    WordRep w.reverse R L := by
  unfold WordRep at h ⊢
  rw [h]
  simp [List.reverse_append,List.append_assoc]

theorem pad_side (w : List Bool) (n : Nat) : SideEq w (w++List.replicate n false) := by
  simpa only [List.append_nil,zeros] using sideAppend w (zeros_eq n)

theorem wordPad {w : Word} {L R : List Bool} (h : WordRep w L R) (l r : Nat) :
    WordRep (List.replicate l 0 ++ w ++ List.replicate r 0)
      (L++List.replicate l false) (R++List.replicate r false) := by
  unfold WordRep at h ⊢
  rw [h]
  simp [List.reverse_append,List.append_assoc]

theorem strip_one {w : Word} {L R : List Bool} (h : WordRep (0::w) L R) :
    ∃ L', WordRep w L' R ∧ SideEq L L' := by
  unfold WordRep at h
  cases hL : L.reverse with
  | nil => simp [hL,enc] at h
  | cons b tail =>
    rw [hL] at h
    cases b
    · simp [enc] at h
      refine ⟨tail.reverse,?_,?_⟩
      · simpa [WordRep,enc] using h
      · have he : L = tail.reverse++[false] := by
          simpa using congrArg List.reverse hL
        rw [he]
        exact sideSymm (pad_side tail.reverse 1)
    · simp [enc] at h

theorem strip_left (l : Nat) {w : Word} {L R : List Bool}
    (h : WordRep (List.replicate l 0 ++ w) L R) :
    ∃ L', WordRep w L' R ∧ SideEq L L' := by
  induction l generalizing L with
  | zero => exact ⟨L,h,sideRefl L⟩
  | succ l ih =>
    obtain ⟨L',h',hs⟩ := strip_one h
    obtain ⟨L'',h'',hs'⟩ := ih h'
    exact ⟨L'',h'',sideTrans hs hs'⟩

theorem strip_pad {x y : Word} {L R : List Bool} (h : WordRep x L R)
    (hp : ZeroPad x y) :
    ∃ L' R', WordRep y L' R' ∧ SideEq L L' ∧ SideEq R R' := by
  obtain ⟨l,r,he⟩ := hp
  rw [he,List.append_assoc] at h
  obtain ⟨L',h',hl⟩ := strip_left l h
  have hr := wordRev h'
  simp only [List.reverse_append,List.reverse_replicate] at hr
  obtain ⟨R',hr',hs⟩ := strip_left r hr
  exact ⟨L',R',by simpa using wordRev hr',hl,hs⟩

theorem scanCfg_congr (back : Bool) {L L' R R' : List Bool}
    (hl : SideEq L L') (hr : SideEq R R') :
    Same (scanCfg back L R) (scanCfg back L' R') := by
  cases back
  · exact sect_congr .C hl hr
  · exact sect_congr .T hr hl

theorem feed_marked (back : Bool) (u v : List Bool) :
    feed (tr back) 0 (enc u ++ [2] ++ enc v) =
      (do let (q,o,c) ← feed (tr back) 2 (enc v); pure (q,enc u++o,c)) := by
  have hm : feed (tr back) 0 [2] = some (2,[],0) := by cases back <;> rfl
  rw [List.append_assoc,feed_append_eq,copy_before]
  simp only [Option.bind_some]
  change (do let (q,o,c) ← feed (tr back) 0 ([2]++enc v); pure (q,enc u++o,0+c)) = _
  rw [feed_append_eq,hm]
  simp
  cases h : feed (tr back) 2 (enc v) with
  | none => simp [h]
  | some z => obtain ⟨q,o,c⟩ := z; simp [h]

theorem sweep_sound (back : Bool) (x y : Word) (cost : Nat)
    (h : Sweep back x y cost) {L R : List Bool} (hx : WordRep x L R) :
    ∃ L' R', WordRep y L' R' ∧
      Reach table cost (scanCfg back L R) (scanCfg (!back) L' R') := by
  obtain ⟨out,hf,hp⟩ := h
  let Lp := L++List.replicate 4 false
  let Rp := R++List.replicate 4 false
  have hw : WordRep (pad++x++pad) Lp Rp := wordPad hx 4 4
  change feed (tr back) 0 (pad++x++pad) = some (1,out,cost) at hf
  unfold WordRep at hw
  rw [hw,feed_marked] at hf
  cases hs : feed (tr back) 2 (enc Rp) with
  | none => simp [hs] at hf
  | some z =>
    obtain ⟨q,o,n⟩ := z
    simp [hs] at hf
    obtain ⟨rfl,rfl,rfl⟩ := hf
    obtain ⟨a,b,ho,hr⟩ := scan_sound back Rp Lp o n hs
    have hrep : WordRep (enc Lp.reverse ++ o).reverse b (a.reverse++Lp) := by
      unfold WordRep
      rw [ho]
      simp [List.reverse_append,List.append_assoc]
    obtain ⟨L',R',hy,hl,hrr⟩ := strip_pad hrep (by simpa only [enc_reverse] using hp)
    refine ⟨L',R',hy,?_⟩
    exact outCongr (inCongr hr (scanCfg_congr back (sideSymm (pad_side L 4)) (sideSymm (pad_side R 4))))
      (scanCfg_congr (!back) hl hrr)

def phaseAfter : Nat → Bool → Bool
  | 0,b => b
  | n+1,b => phaseAfter n (!b)

theorem chain_sound {n back x y cost} (h : SweepChain n back x y cost)
    {L R : List Bool} (hx : WordRep x L R) :
    ∃ L' R', WordRep y L' R' ∧
      Reach table cost (scanCfg back L R) (scanCfg (phaseAfter n back) L' R') := by
  induction h generalizing L R with
  | nil back w => exact ⟨L,R,hx,reachRefl table _⟩
  | @cons n back x y z c d hs hc ih =>
    obtain ⟨L',R',hy,hr⟩ := sweep_sound back x y c hs hx
    obtain ⟨L'',R'',hz,hr'⟩ := ih hy
    exact ⟨L'',R'',hz,joinR hr hr'⟩

#print axioms chain_sound


theorem dec_enc (w : List Bool) : (enc w).map (·==1) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [enc] at ih ⊢ <;> exact ih

theorem enc_inj {a b : List Bool} (h : enc a = enc b) : a=b := by
  simpa only [dec_enc] using congrArg (List.map (·==1)) h

theorem take_marker (u v : List Bool) :
    (enc u ++ [2] ++ enc v).takeWhile (· != 2) = enc u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [enc,List.takeWhile] at ih ⊢ <;> exact ih

theorem word_unique {w : Word} {L R L' R' : List Bool}
    (h : WordRep w L R) (h' : WordRep w L' R') : L=L' ∧ R=R' := by
  unfold WordRep at h h'
  have e := h.symm.trans h'
  have eL : L.reverse=L'.reverse := enc_inj (by
    simpa only [take_marker] using congrArg (List.takeWhile (· != 2)) e)
  have he : L=L' := by simpa using congrArg List.reverse eL
  subst L'
  have er : enc R = enc R' := by simpa using e
  exact ⟨rfl,enc_inj er⟩

def leftWord (k : Nat) : List Bool :=
  [true,true,false,false,true,false,false] ++ List.replicate (10+164*k) true ++
    [false,false] ++ List.replicate 48 true ++ [false,false,true,true,true,true]

theorem seed_rep (k : Nat) : WordRep (eval seed k) [true] (leftWord k) := by
  unfold WordRep leftWord
  simp only [eval,seed,rep_replicate,enc_append,enc_ones,List.append_assoc]
  change [1,2,1,1,0,0,1,0,0] ++ (List.replicate 10 1 ++
      (List.replicate (164*k) 1 ++ ([0,0] ++ (List.replicate 48 1 ++ [0,0,1,1,1,1])))) =
    [1,2,1,1,0,0,1,0,0] ++ (List.replicate (10+164*k) 1 ++
      ([0,0] ++ (List.replicate 48 1 ++ [0,0,1,1,1,1])))
  rw [← List.append_assoc (List.replicate 10 1),List.replicate_append_replicate]

def family (k : Nat) : Z0 := scanCfg true [true] (leftWord k)

theorem growth (k : Nat) :
    Reach table (15608+11726*k) (family k) (family (k+1)) := by
  obtain ⟨L,R,h,hr⟩ := chain_sound (affine_epoch k) (seed_rep k)
  obtain ⟨rfl,rfl⟩ := word_unique h (seed_rep (k+1))
  exact hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem entry : Reach table 2382 ⟨0,[],[]⟩ (family 0) := by
  apply exactReach
  decide +kernel

#print axioms growth
#print axioms entry

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent24Raw45Pad.never_of_growth table family 2382 (fun k => 15608+11726*k)
    entry (by intro k; omega) growth m hm

#print axioms never
end BB6.Agent32R39Machine
