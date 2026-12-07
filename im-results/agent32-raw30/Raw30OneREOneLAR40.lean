import Raw45PadZipper
namespace BB6.Agent32Raw30OneREOneLAR40
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45Pad
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def d (b : Bool) (s : Fin 17) : Fin 17 :=
  match s.val,b with
  | 0,false => 0 | 0,true => 1
  | 1,false => 2 | 1,true => 3
  | 2,false => 4 | 2,true => 1
  | 3,false => 5 | 3,true => 3
  | 4,false => 6 | 4,true => 1
  | 5,false => 7 | 5,true => 8
  | 6,false => 9 | 6,true => 8
  | 7,false => 10 | 7,true => 11
  | 8,false => 12 | 8,true => 11
  | 9,false => 1 | 9,true => 11
  | 10,false => 13 | 10,true => 11
  | 11,_ => 11
  | 12,false => 14 | 12,true => 3
  | 13,false => 3 | 13,true => 11
  | 14,false => 15 | 14,true => 1
  | 15,false => 16 | 15,true => 8
  | 16,false => 8 | 16,true => 11
  | _,_ => 11

def ok (s : Fin 17) : Bool :=
  match s.val with | 0 | 2 | 4 | 5 | 6 | 14 | 15 => true | _ => false
def mid (s : Fin 17) : Bool :=
  match s.val with | 2 | 4 | 14 => true | _ => false
def st : List Bool → Fin 17
  | [] => 0
  | b::w => d b (st w)
def Safe (w : List Bool) : Prop := ok (st w) = true
def Mid (w : List Bool) : Prop := mid (st w) = true

-- All finite checks are kernel computation, without native_decide.
theorem f1 : ∀ s : Fin 17, ok (d true s) = false := by decide
theorem f0011 : ∀ s : Fin 17, ok (d false (d false (d true (d true s)))) = false := by decide
theorem f00001 : ∀ s : Fin 17, ok (d false (d false (d false (d false (d true s))))) = false := by decide
theorem f01 : ∀ s : Fin 17, ok (d false (d true s)) = true → ok (d false s) = true := by decide
theorem f0001 : ∀ s : Fin 17, ok (d false (d false (d false (d true s)))) = true → ok s = true := by decide
theorem f00000 : ∀ s : Fin 17, ok (d false (d false (d false (d false (d false s))))) = true → ok s = true := by decide
theorem f0010 : ∀ s : Fin 17, ok (d false (d false (d true (d false s)))) = true → ok (d false (d true s)) = true := by decide
theorem fm001 : ∀ s : Fin 17, ok s = true → mid (d false (d false (d true s))) = true := by decide
theorem fm01 : ∀ s : Fin 17, mid s = true → mid (d false (d true s)) = true := by decide
theorem fmSafe : ∀ s : Fin 17, mid s = true → ok s = true := by decide
theorem fmExit : ∀ s : Fin 17, mid (d false s) = true → ok (d false (d true s)) = true := by decide
theorem fm1 : ∀ s : Fin 17, mid (d true s) = false := by decide
theorem f0101 : ∀ s : Fin 17, ok s = true → ok (d false (d true (d false (d true s)))) = true := by decide
theorem bad1 (w : List Bool) : ¬ Safe (true::w) := by
  intro h; change ok (d true (st w)) = true at h
  rw [f1] at h; contradiction
theorem bad0011 (w : List Bool) : ¬ Safe (false::false::true::true::w) := by
  intro h; change ok (d false (d false (d true (d true (st w))))) = true at h
  rw [f0011] at h; contradiction
theorem bad00001 (w : List Bool) : ¬ Safe (false::false::false::false::true::w) := by
  intro h; change ok (d false (d false (d false (d false (d true (st w)))))) = true at h
  rw [f00001] at h; contradiction
theorem s01 {w : List Bool} (h : Safe (false::true::w)) : Safe (false::w) := f01 (st w) h
theorem s0001 {w : List Bool} (h : Safe (false::false::false::true::w)) : Safe w := f0001 (st w) h
theorem s00000 {w : List Bool} (h : Safe (false::false::false::false::false::w)) : Safe w := f00000 (st w) h
theorem s0010 {w : List Bool} (h : Safe (false::false::true::false::w)) : Safe (false::true::w) := f0010 (st w) h
theorem m001 {w : List Bool} (h : Safe w) : Mid (false::false::true::w) := fm001 (st w) h
theorem m01 {w : List Bool} (h : Mid w) : Mid (false::true::w) := fm01 (st w) h
theorem mSafe {w : List Bool} (h : Mid w) : Safe w := fmSafe (st w) h
theorem mExit {w : List Bool} (h : Mid (false::w)) : Safe (false::true::w) := fmExit (st w) h
theorem s0101 {w : List Bool} (h : Safe w) : Safe (false::true::false::true::w) := f0101 (st w) h
theorem mHead {w : List Bool} (h : Mid w) : ∃ U, w=false::U := by
  cases w with
  | nil => simp [Mid,st,mid] at h
  | cons b w =>
    cases b with
    | false => exact ⟨w,rfl⟩
    | true =>
      change mid (d true (st w)) = true at h
      rw [fm1] at h
      contradiction
theorem stPad (w : List Bool) : st (w++[false,false,false,false,false]) = st w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,st,ih]

theorem splitLong (w : List Bool) (h : Safe w) (hl : 5 ≤ w.length) :
    ∃ U, w=false::true::U ∨ w=false::false::false::true::U ∨
      w=false::false::false::false::false::U ∨ w=false::false::true::false::U := by
  rcases w with _|⟨b,w⟩
  · simp at hl
  rcases w with _|⟨c,w⟩
  · simp at hl
  rcases w with _|⟨e,w⟩
  · simp at hl
  rcases w with _|⟨f,w⟩
  · simp at hl
  rcases w with _|⟨g,U⟩
  · simp at hl
  cases b with
  | true => exact False.elim (bad1 _ h)
  | false =>
    cases c with
    | true => exact ⟨e::f::g::U,Or.inl rfl⟩
    | false =>
      cases e with
      | true =>
        cases f with
        | true => exact False.elim (bad0011 _ h)
        | false => exact ⟨g::U,Or.inr (Or.inr (Or.inr rfl))⟩
      | false =>
        cases f with
        | true => exact ⟨g::U,Or.inr (Or.inl rfl)⟩
        | false =>
          cases g with
          | true => exact False.elim (bad00001 _ h)
          | false => exact ⟨U,Or.inr (Or.inr (Or.inl rfl))⟩

def o : Nat → List Bool
  | 0 => []
  | n+1 => true::o n
/-- Each n encodes one zero followed by n+1 ones. -/
def enc : List Nat → List Bool
  | [] => []
  | n::ns => false::true::(o n++enc ns)
def A (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def X (n : Nat) (ns : List Nat) (w : List Bool) := A (enc (n::ns)) w
def Y (ns : List Nat) (w : List Bool) := A (enc ns) (true::false::true::w)
def N (ns : List Nat) (w : List Bool) := A (false::enc ns) (true::false::true::w)

-- Exact arbitrary-tail transition kernels.  Left words in A exclude the head.
theorem x01 (n : Nat) (ns : List Nat) (U : List Bool) :
    run0 table 5 (X n ns (false::true::U)) = some (X (n+1) ns (false::U)) := rfl
theorem x0001 (n : Nat) (ns : List Nat) (U : List Bool) :
    run0 table 6 (X n ns (false::false::false::true::U)) = some (X 2 (n::ns) U) := rfl
theorem x00000 (n : Nat) (ns : List Nat) (U : List Bool) :
    run0 table 10 (X n ns (false::false::false::false::false::U)) = some (Y (0::n::ns) U) := rfl
theorem x0010 (n : Nat) (ns : List Nat) (U : List Bool) :
    run0 table 15 (X (n+1) ns (false::false::true::false::U)) = some (Y (n::ns) (false::true::U)) := rfl
theorem yEnter (ns : List Nat) (w : List Bool) :
    run0 table 1 (Y ns w) = some (D (enc ns) (false::false::true::w)) := rfl
theorem scanOne (ns : List Nat) (v : List Bool) :
    run0 table 2 (D (enc (0::ns)) v) = some (D (enc ns) (false::true::v)) := rfl
theorem scanTwo (m : Nat) (ns : List Nat) (v : List Bool) :
    run0 table 5 (D (enc (1::m::ns)) v) = some (X (m+1) ns (false::true::v)) := rfl
theorem scanTwoEnd (v : List Bool) :
    run0 table 5 (D [false,true,true,false] v) = some (X 0 [] (false::true::v)) := rfl
theorem scanThree (ns : List Nat) (v : List Bool) :
    run0 table 4 (D (enc (2::ns)) v) = some (N ns v) := rfl
theorem scanMany (n : Nat) (ns : List Nat) (v : List Bool) :
    run0 table 4 (D (enc ((n+3)::ns)) v) = some (Y (n::ns) v) := rfl
theorem scanEnd (v : List Bool) :
    run0 table 8 (D [false,false,false] (false::v)) = some (X 0 [] (false::true::v)) := rfl
theorem normOne (ns : List Nat) (w : List Bool) :
    run0 table 8 (N (0::ns) w) = some (N ns (false::true::w)) := rfl
theorem normMany (n : Nat) (ns : List Nat) (w : List Bool) :
    run0 table 8 (N ((n+1)::ns) w) = some (Y (n::ns) (false::true::w)) := rfl
theorem normEnd (w : List Bool) :
    run0 table 9 (A [false,false,false] (true::false::true::w)) =
      some (X 0 [] (false::true::false::true::w)) := rfl

theorem zeros2 : SideEq [] [false,false] := sideTrans zeroEq (sideCons rfl zeroEq)
theorem zeros3 : SideEq [] [false,false,false] := sideTrans zeroEq (sideCons rfl zeros2)
theorem zeros5 : SideEq [] [false,false,false,false,false] :=
  sideTrans zeroEq (sideCons rfl (sideTrans zeroEq (sideCons rfl zeros3)))
theorem aCongr (L : List Bool) {R R' : List Bool} (h : SideEq R R') :
    Same (A L R) (A L R') := ⟨rfl,sideCons (sideHead h) (sideRefl L),sideTail h⟩
theorem aLeftCongr {L L' : List Bool} (R : List Bool) (h : SideEq L L') :
    Same (A L R) (A L' R) := ⟨rfl,sideCons rfl h,sideRefl _⟩
theorem dLeftCongr {L L' : List Bool} (v : List Bool) (h : SideEq L L') :
    Same (D L v) (D L' v) := ⟨rfl,h,sideRefl _⟩

inductive Good : Z0 → Prop
  | x (n : Nat) (ns : List Nat) (w : List Bool) (h : Safe w)
      (g : n=0 → ∃ U, w=false::true::U) : Good (X n ns w)
  | y (ns : List Nat) (w : List Bool) (h : Safe w) : Good (Y ns w)
  | scan (ns : List Nat) (v : List Bool) (h : Mid v) : Good (D (enc ns) v)
  | norm (ns : List Nat) (w : List Bool) (h : Mid w) : Good (N ns w)

def Return (x : Z0) : Prop := ∃ n y, 0<n ∧ Reach table n x y ∧ Good y
theorem returnIn {x y : Z0} (e : Same x y) (h : Return y) : Return x := by
  obtain ⟨n,v,hn,hr,hg⟩ := h
  exact ⟨n,v,hn,inCongr hr (sameSymm e),hg⟩
theorem ret {x y : Z0} {n : Nat} (hn : 0<n) (h : run0 table n x = some y) (g : Good y) : Return x :=
  ⟨n,y,hn,exactReach h,g⟩

theorem xReturnLong (n : Nat) (ns : List Nat) (w : List Bool) (h : Safe w)
    (g : n=0 → ∃ U, w=false::true::U) (hl : 5≤w.length) : Return (X n ns w) := by
  obtain ⟨U,he|he|he|he⟩ := splitLong w h hl
  · subst w
    exact ret (by decide) (x01 n ns U) (Good.x (n+1) ns _ (s01 h) (by omega))
  · subst w
    exact ret (by decide) (x0001 n ns U) (Good.x 2 _ _ (s0001 h) (by omega))
  · subst w
    exact ret (by decide) (x00000 n ns U) (Good.y _ _ (s00000 h))
  · subst w
    cases n with
    | zero =>
      obtain ⟨V,hV⟩ := g rfl
      simp at hV
    | succ n => exact ret (by decide) (x0010 n ns U) (Good.y _ _ (s0010 h))

theorem xReturn (n : Nat) (ns : List Nat) (w : List Bool) (h : Safe w)
    (g : n=0 → ∃ U, w=false::true::U) : Return (X n ns w) := by
  let w' := w++[false,false,false,false,false]
  have hw' : Safe w' := by
    change ok (st (w++[false,false,false,false,false]))=true
    rw [stPad]; exact h
  have g' : n=0 → ∃ U, w'=false::true::U := by
    intro hn
    obtain ⟨U,hU⟩ := g hn
    exact ⟨U++[false,false,false,false,false],by simp [w',hU]⟩
  have hl : 5≤w'.length := by simp [w']
  exact returnIn (aCongr (enc (n::ns)) (by
    simpa only [List.append_nil] using sideAppend w zeros5)) (xReturnLong n ns w' hw' g' hl)

theorem scanReturn (ns : List Nat) (v : List Bool) (h : Mid v) :
    Return (D (enc ns) v) := by
  cases ns with
  | nil =>
    obtain ⟨U,rfl⟩ := mHead h
    exact returnIn (dLeftCongr _ zeros3)
      (ret (by decide) (scanEnd U) (Good.x 0 [] _ (mExit h) (fun _ => ⟨U,rfl⟩)))
  | cons n ns =>
    cases n with
    | zero =>
      exact ret (by decide) (scanOne ns v) (Good.scan _ _ (m01 h))
    | succ n =>
      cases n with
      | zero =>
        cases ns with
        | nil =>
          exact returnIn (dLeftCongr v (sideCons rfl (sideCons rfl (sideCons rfl zeroEq))))
            (ret (by decide) (scanTwoEnd v) (Good.x 0 [] _ (mSafe (m01 h)) (fun _ => ⟨v,rfl⟩)))
        | cons m ns =>
          exact ret (by decide) (scanTwo m ns v) (Good.x (m+1) ns _ (mSafe (m01 h)) (by omega))
      | succ n =>
        cases n with
        | zero => exact ret (by decide) (scanThree ns v) (Good.norm _ _ h)
        | succ n => exact ret (by decide) (scanMany n ns v) (Good.y _ _ (mSafe h))

theorem normReturn (ns : List Nat) (w : List Bool) (h : Mid w) :
    Return (N ns w) := by
  cases ns with
  | nil =>
    exact returnIn (aLeftCongr _ (sideCons rfl zeros2))
      (ret (by decide) (normEnd w)
        (Good.x 0 [] _ (s0101 (mSafe h)) (fun _ => ⟨false::true::w,rfl⟩)))
  | cons n ns =>
    cases n with
    | zero => exact ret (by decide) (normOne ns w) (Good.norm _ _ (m01 h))
    | succ n => exact ret (by decide) (normMany n ns w) (Good.y _ _ (mSafe (m01 h)))

theorem goodReturn {x : Z0} (h : Good x) : Return x := by
  cases h with
  | x n ns w h g => exact xReturn n ns w h g
  | y ns w h => exact ret (by decide) (yEnter ns w) (Good.scan _ _ (m001 h))
  | scan ns v h => exact scanReturn ns v h
  | norm ns w h => exact normReturn ns w h

theorem arbitrary : ∀ k : Nat, ∃ t y, k ≤ t ∧ Reach table t ⟨0,[],[]⟩ y ∧ Good y := by
  intro k
  induction k with
  | zero =>
    exact ⟨10,Y [0] [],by decide,exactReach (show run0 table 10 ⟨0,[],[]⟩=some (Y [0] []) by rfl),
      Good.y _ _ (by decide)⟩
  | succ k ih =>
    obtain ⟨t,x,ht,hr,hg⟩ := ih
    obtain ⟨n,y,hn,hs,hy⟩ := goodReturn hg
    exact ⟨t+n,y,by omega,joinR hr hs,hy⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,y,ht,hr,_⟩ := arbitrary n
  obtain ⟨c,hc,_⟩ := hr
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some c :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hc
  cases he : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [he] at hz
  | some z =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases h : run m n blank with
    | none => simp [h] at H
    | some _ => rfl

#print axioms goodReturn
#print axioms arbitrary
#print axioms never
end BB6.Agent32Raw30OneREOneLAR40
