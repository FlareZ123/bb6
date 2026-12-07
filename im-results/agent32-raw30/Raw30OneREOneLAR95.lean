import Raw45PadZipper
namespace BB6.Agent32Raw30OneREOneLAR95
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45Pad
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none
def o : Nat → List Bool
  | 0 => []
  | n+1 => true::o n
def z : Nat → List Bool
  | 0 => []
  | n+1 => false::z n
theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,o,o,ih]
    rfl
theorem z_add (a b : Nat) : z (a+b) = z a ++ z b := by
  induction a with
  | zero => simp [z]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,z,z,ih]
    rfl

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def C (L U : List Bool) : Z0 := ⟨2,U.headD false::L,U.tail⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def B (L U : List Bool) : Z0 := ⟨1,U.headD false::L,U.tail⟩

theorem bSweep (n : Nat) (L U : List Bool) :
    run0 table n (B L (o n++U)) = some (B (z n++L) U) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 1 (B L (o (n+1)++U)) = some (B (false::L) (o n++U)) := rfl
    have H := join0 h1 (ih (false::L))
    have hz : z n++false::L = z (n+1)++L := by
      rw [z_add,List.append_assoc]; rfl
    rw [hz,show 1+n=n+1 by omega] at H
    exact H
theorem dSweep (n : Nat) (L R : List Bool) :
    run0 table n (D (o n++L) R) = some (D L (z n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 1 (D (o (n+1)++L) R) = some (D (o n++L) (false::R)) := rfl
    have H := join0 h1 (ih (false::R))
    have hz : z n++false::R = z (n+1)++R := by
      rw [z_add,List.append_assoc]; rfl
    rw [hz,show 1+n=n+1 by omega] at H
    exact H

theorem enterC (n : Nat) (L U : List Bool) :
    run0 table (n+2) (A (false::L) (o n++false::U)) =
      some (C (true::(z n++true::L)) U) := by
  have h1 : run0 table 1 (A (false::L) (o n++false::U)) =
      some (B (true::L) (o n++false::U)) := rfl
  have h2 := bSweep n (true::L) (false::U)
  have h3 : run0 table 1 (B (z n++true::L) (false::U)) =
      some (C (true::(z n++true::L)) U) := rfl
  have H := join0 (join0 h1 h2) h3
  rw [show 1+n+1=n+2 by omega] at H
  exact H

theorem c10 (Z V : List Bool) :
    run0 table 2 (C (true::false::false::Z) (true::false::V)) =
      some (A (true::true::false::false::Z) (true::V)) := rfl
theorem c11 (Z V : List Bool) :
    run0 table 8 (C (true::false::false::Z) (true::true::V)) =
      some (A (true::true::Z) (true::false::true::V)) := rfl
theorem c0111 (Z V : List Bool) :
    run0 table 14 (C (true::false::false::Z) (false::true::true::true::V)) =
      some (A (true::true::false::false::Z) (true::false::true::V)) := rfl
theorem c001 (Z V : List Bool) :
    run0 table 12 (C (true::false::false::Z) (false::false::true::V)) =
      some (A (true::true::Z) (true::false::false::true::V)) := rfl
theorem c000 (Z V : List Bool) :
    run0 table 5 (C (true::false::false::Z) (false::false::false::V)) =
      some (A (true::true::true::false::false::Z) (true::V)) := rfl
theorem blankReturn (L : List Bool) :
    run0 table 7 (A (false::L) []) =
      some (A (true::true::true::true::L) [true]) := rfl

theorem aTwo (L R : List Bool) :
    run0 table 3 (A (true::true::false::false::L) R) =
      some (A (false::L) (true::true::true::R)) := rfl
theorem aMany (n : Nat) (L R : List Bool) :
    run0 table (n+8) (A (true::true::true::true::(o n++false::false::L)) R) =
      some (A (true::true::L) (true::(z n++true::true::true::R))) := by
  have h1 : run0 table 3 (A (true::true::true::true::(o n++false::false::L)) R) =
    some (D (o (n+1)++false::false::L) (true::true::true::R)) := rfl
  have h2 := dSweep (n+1) (false::false::L) (true::true::true::R)
  have h3 : run0 table 4 (D (false::false::L) (z (n+1)++true::true::true::R)) =
    some (A (true::true::L) (true::(z n++true::true::true::R))) := rfl
  have H := join0 (join0 h1 h2) h3
  rw [show 3+(n+1)+4=n+8 by omega] at H
  exact H
theorem aThreeLong (L R : List Bool) :
    run0 table 13 (A (true::true::true::false::false::false::false::L) R) =
      some (A (true::true::L) (true::false::true::true::true::R)) := rfl
theorem aThreeNext (n : Nat) (L R : List Bool) :
    run0 table (n+14) (A (true::true::true::false::false::true::(o n++false::false::L)) R) =
      some (A (true::true::L) (true::(z (n+2)++true::true::true::R))) := by
  have h1 : run0 table 9 (A (true::true::true::false::false::true::(o n++false::false::L)) R) =
    some (D (true::(o n++false::false::L)) (false::false::true::true::true::R)) := rfl
  have h2 := dSweep (n+1) (false::false::L) (false::false::true::true::true::R)
  have h3 : run0 table 4 (D (false::false::L) (z (n+1)++false::false::true::true::true::R)) =
    some (A (true::true::L) (true::(z (n+2)++true::true::true::R))) := by
    have hz : z n++false::false::true::true::true::R = z (n+2)++true::true::true::R := by
      rw [z_add,List.append_assoc]; rfl
    change run0 table 4 (D (false::false::L) (false::(z n++false::false::true::true::true::R))) = _
    rw [← hz]
    rfl
  have H := join0 (join0 h1 h2) h3
  rw [show 9+(n+1)+4=n+14 by omega] at H
  exact H

/-- Left stack after the scanned zero, or after the first two scanned ones:
    every zero block is a concatenation of pairs. -/
inductive Pair : List Bool → Prop
  | nil : Pair []
  | one {L} : Pair L → Pair (true::L)
  | two {L} : Pair L → Pair (false::false::L)

/-- A regular right word of single zeros and quadruples of ones. -/
inductive Quad : List Bool → Prop
  | nil : Quad []
  | zero {R} : Quad R → Quad (false::R)
  | four {R} : Quad R → Quad (true::true::true::true::R)

inductive Tail : List Bool → Prop
  | nil : Tail []
  | plain {R} : Quad R → Tail (false::R)
  | special (m : Nat) {R} : Quad R → Tail (false::(o (m+1)++R))

inductive Good : Z0 → Prop
  | zeroBlank {L} : Pair L → Good (A (false::L) [])
  | zeroRun {L V} (k : Nat) : Pair L → Tail V →
      Good (A (false::L) (o (4*k+4)++V))
  | onePlain {L R} : Pair L → Quad R → Good (A (true::true::L) (true::R))
  | oneSpecial {L V} (k m : Nat) : Pair L → L.headD false=false → Quad V →
      Good (A (true::true::L) (true::(o (4*k)++false::(o (m+1)++V))))

theorem pairZ (n : Nat) {L : List Bool} (h : Pair L) :
    Pair (z (2*n)++L) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    exact Pair.two ih
theorem quadO (n : Nat) {R : List Bool} (h : Quad R) :
    Quad (o (4*n)++R) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 4*(n+1)=4*n+4 by omega]
    exact Quad.four ih
theorem quadZ (n : Nat) {R : List Bool} (h : Quad R) :
    Quad (z n++R) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Quad.zero ih
theorem quadSplit {R : List Bool} (h : Quad R) :
    ∃ k V, R=o (4*k)++V ∧ Tail V := by
  induction h with
  | nil => exact ⟨0,[],rfl,Tail.nil⟩
  | @zero R h => exact ⟨0,false::R,rfl,Tail.plain h⟩
  | @four R h ih =>
    obtain ⟨k,V,e,hV⟩ := ih
    refine ⟨k+1,V,?_,hV⟩
    rw [e,show 4*(k+1)=4*k+4 by omega]
    rfl
theorem pairSplit {L : List Bool} (h : Pair L) :
    (∃ n, L=o n) ∨ ∃ n U, L=o n++false::false::U ∧ Pair U := by
  induction h with
  | nil => exact Or.inl ⟨0,rfl⟩
  | @two U h => exact Or.inr ⟨0,U,rfl,h⟩
  | @one L h ih =>
    rcases ih with ⟨n,e⟩ | ⟨n,U,e,hU⟩
    · exact Or.inl ⟨n+1,by rw [e]; rfl⟩
    · exact Or.inr ⟨n+1,U,by rw [e]; rfl,hU⟩

theorem zerosEq (n : Nat) : SideEq [] (z n) := by
  induction n with
  | zero => exact sideRefl []
  | succ n ih =>
    exact sideTrans zeroEq (sideCons rfl ih)
theorem padZ (L : List Bool) (n : Nat) : SideEq L (L++z n) := by
  simpa only [List.append_nil] using sideAppend L (zerosEq n)
theorem padAL (L R : List Bool) (n : Nat) : Same (A L R) (A (L++z n) R) :=
  ⟨rfl,padZ L n,sideRefl R⟩
theorem padAR (L R : List Bool) (n : Nat) : Same (A L R) (A L (R++z n)) :=
  ⟨rfl,sideRefl L,padZ R n⟩
theorem cCongr (L : List Bool) {U V : List Bool} (h : SideEq U V) :
    Same (C L U) (C L V) :=
  ⟨rfl,sideCons (sideHead h) (sideRefl L),sideTail h⟩
theorem padC (L U : List Bool) (n : Nat) : Same (C L U) (C L (U++z n)) :=
  cCongr L (padZ U n)

def Cframe (W U : List Bool) : Z0 :=
  C (true::false::false::false::false::W) U

def Return (x : Z0) : Prop := ∃ n y, 0<n ∧ Reach table n x y ∧ Good y

theorem returnIn {x y : Z0} (e : Same x y) (h : Return y) : Return x := by
  obtain ⟨n,v,hn,hr,hg⟩ := h
  exact ⟨n,v,hn,inCongr hr (sameSymm e),hg⟩
theorem returnJoin {x y : Z0} {n : Nat} (h : Reach table n x y) (g : Return y) :
    Return x := by
  obtain ⟨k,v,hk,hr,hg⟩ := g
  exact ⟨n+k,v,by omega,joinR h hr,hg⟩

theorem cRet000 (W V : List Bool) (hW : Pair W) (hV : Quad V) :
    Return (Cframe W (false::false::false::V)) := by
  exact ⟨5,_,by decide,exactReach (c000 (false::false::W) V),
    Good.onePlain (Pair.one (Pair.two (Pair.two hW))) hV⟩
theorem cRet10 (W V : List Bool) (hW : Pair W) (hV : Quad V) :
    Return (Cframe W (true::false::V)) := by
  exact ⟨2,_,by decide,exactReach (c10 (false::false::W) V),
    Good.onePlain (Pair.two (Pair.two hW)) hV⟩
theorem cRet11 (W : List Bool) (m : Nat) (V : List Bool) (hW : Pair W) (hV : Quad V) :
    Return (Cframe W (true::true::(o m++V))) := by
  exact ⟨8,_,by decide,exactReach (c11 (false::false::W) (o m++V)),
    Good.oneSpecial 0 m (Pair.two hW) rfl hV⟩
theorem cRet0111 (W : List Bool) (m : Nat) (V : List Bool) (hW : Pair W) (hV : Quad V) :
    Return (Cframe W (false::true::true::true::(o m++V))) := by
  exact ⟨14,_,by decide,exactReach (c0111 (false::false::W) (o m++V)),
    Good.oneSpecial 0 m (Pair.two (Pair.two hW)) rfl hV⟩
theorem cRet001 (W V : List Bool) (hW : Pair W) (hV : Quad V) :
    Return (Cframe W (false::false::true::true::true::true::V)) := by
  exact ⟨12,_,by decide,exactReach (c001 (false::false::W) (true::true::true::V)),
    Good.onePlain (Pair.two hW) (Quad.zero (Quad.zero (Quad.four hV)))⟩

theorem cBlank (W : List Bool) (hW : Pair W) : Return (Cframe W []) :=
  returnIn (padC _ [] 3) (cRet000 W [] hW Quad.nil)
theorem cOneZero (W : List Bool) (hW : Pair W) : Return (Cframe W [false]) :=
  returnIn (padC _ [false] 2) (cRet000 W [] hW Quad.nil)
theorem cTwoZero (W : List Bool) (hW : Pair W) : Return (Cframe W [false,false]) :=
  returnIn (padC _ [false,false] 1) (cRet000 W [] hW Quad.nil)
theorem cOneOne (W : List Bool) (hW : Pair W) : Return (Cframe W [true]) :=
  returnIn (padC _ [true] 1) (cRet10 W [] hW Quad.nil)

theorem cPlain (W U : List Bool) (hW : Pair W) (hU : Quad U) :
    Return (Cframe W U) := by
  cases hU with
  | nil => exact cBlank W hW
  | @four V hV => exact cRet11 W 2 V hW hV
  | @zero U hU =>
    cases hU with
    | nil => exact cOneZero W hW
    | @four V hV => exact cRet0111 W 1 V hW hV
    | @zero U hU =>
      cases hU with
      | nil => exact cTwoZero W hW
      | @four V hV => exact cRet001 W V hW hV
      | @zero V hV => exact cRet000 W V hW hV

theorem cSpecial (W : List Bool) (m : Nat) (V : List Bool) (hW : Pair W) (hV : Quad V) :
    Return (Cframe W (o (m+1)++V)) := by
  cases m with
  | succ m => exact cRet11 W m V hW hV
  | zero =>
    cases hV with
    | nil => exact cOneOne W hW
    | @zero U hU => exact cRet10 W U hW hU
    | @four U hU => exact cRet11 W 3 U hW hU

theorem zeroRunReturn (k : Nat) (L V : List Bool) (hL : Pair L) (hV : Tail V) :
    Return (A (false::L) (o (4*k+4)++V)) := by
  let W := z (4*k)++true::L
  have hW : Pair W := by
    dsimp [W]
    have h := pairZ (2*k) (Pair.one hL)
    rwa [show 2*(2*k)=4*k by omega] at h
  have stepC (U : List Bool) :
      run0 table (4*k+4+2) (A (false::L) (o (4*k+4)++false::U)) =
      some (Cframe W U) := enterC (4*k+4) L U
  cases hV with
  | nil =>
    apply returnIn (y := A (false::L) (o (4*k+4)++[false]))
    · exact ⟨rfl,sideRefl _,by simpa only [A,List.append_nil] using padFalse (o (4*k+4))⟩
    · exact returnJoin (exactReach (stepC [])) (cBlank W hW)
  | @plain U hU => exact returnJoin (exactReach (stepC U)) (cPlain W U hW hU)
  | @special m U hU => exact returnJoin (exactReach (stepC (o (m+1)++U))) (cSpecial W m U hW hU)

theorem zeroFour {L R : List Bool} (hL : Pair L) (hR : Quad R) :
    Good (A (false::L) (true::true::true::true::R)) := by
  obtain ⟨k,V,e,hV⟩ := quadSplit hR
  rw [e]
  exact Good.zeroRun k hL hV

theorem twoPlain (L R : List Bool) (hL : Pair L) (hR : Quad R) :
    Return (A (true::true::false::false::L) (true::R)) :=
  ⟨3,_,by decide,exactReach (aTwo L (true::R)),zeroFour hL hR⟩
theorem twoSpecial (L V : List Bool) (k m : Nat) (hL : Pair L) (hV : Quad V) :
    Return (A (true::true::false::false::L) (true::(o (4*k)++false::(o (m+1)++V)))) :=
  ⟨3,_,by decide,exactReach (aTwo L (true::(o (4*k)++false::(o (m+1)++V)))),
    Good.zeroRun k hL (Tail.special m hV)⟩

theorem manyPlain (n : Nat) (L R : List Bool) (hL : Pair L) (hR : Quad R) :
    Return (A (true::true::true::true::(o n++false::false::L)) (true::R)) :=
  ⟨n+8,_,by omega,exactReach (aMany n L (true::R)),
    Good.onePlain hL (quadZ n (Quad.four hR))⟩
theorem threeLongPlain (L R : List Bool) (hL : Pair L) (hR : Quad R) :
    Return (A (true::true::true::false::false::false::false::L) (true::R)) :=
  ⟨13,_,by decide,exactReach (aThreeLong L (true::R)),
    Good.onePlain hL (Quad.zero (Quad.four hR))⟩
theorem threeNextPlain (n : Nat) (L R : List Bool) (hL : Pair L) (hR : Quad R) :
    Return (A (true::true::true::false::false::true::(o n++false::false::L)) (true::R)) :=
  ⟨n+14,_,by omega,exactReach (aThreeNext n L (true::R)),
    Good.onePlain hL (quadZ (n+2) (Quad.four hR))⟩

theorem onePlainReturn (L R : List Bool) (hL : Pair L) (hR : Quad R) :
    Return (A (true::true::L) (true::R)) := by
  cases hL with
  | nil =>
    exact returnIn (padAL _ _ 2) (twoPlain [] R Pair.nil hR)
  | @two U hU => exact twoPlain U R hU hR
  | @one U hU =>
    cases hU with
    | nil =>
      exact returnIn (padAL _ _ 4) (threeLongPlain [] R Pair.nil hR)
    | @two V hV =>
      cases hV with
      | nil =>
        exact returnIn (padAL _ _ 2) (threeLongPlain [] R Pair.nil hR)
      | @two T hT => exact threeLongPlain T R hT hR
      | @one T hT =>
        rcases pairSplit hT with ⟨n,e⟩ | ⟨n,W,e,hW⟩
        · rw [e]
          exact returnIn (padAL _ _ 2) (threeNextPlain n [] R Pair.nil hR)
        · rw [e]
          exact threeNextPlain n W R hW hR
    | @one V hV =>
      rcases pairSplit hV with ⟨n,e⟩ | ⟨n,W,e,hW⟩
      · rw [e]
        exact returnIn (padAL _ _ 2) (manyPlain n [] R Pair.nil hR)
      · rw [e]
        exact manyPlain n W R hW hR

theorem oneSpecialReturn (L V : List Bool) (k m : Nat) (hL : Pair L)
    (h0 : L.headD false=false) (hV : Quad V) :
    Return (A (true::true::L) (true::(o (4*k)++false::(o (m+1)++V)))) := by
  cases hL with
  | nil => exact returnIn (padAL _ _ 2) (twoSpecial [] V k m Pair.nil hV)
  | @two U hU => exact twoSpecial U V k m hU hV
  | @one U hU => contradiction

theorem goodReturn {x : Z0} (h : Good x) : Return x := by
  cases h with
  | @zeroBlank L hL =>
    exact ⟨7,_,by decide,exactReach (blankReturn L),Good.onePlain (Pair.one (Pair.one hL)) Quad.nil⟩
  | @zeroRun L V k hL hV => exact zeroRunReturn k L V hL hV
  | @onePlain L R hL hR => exact onePlainReturn L R hL hR
  | @oneSpecial L V k m hL h0 hV => exact oneSpecialReturn L V k m hL h0 hV

theorem arbitrary : ∀ k : Nat, ∃ t y, k ≤ t ∧ Reach table t ⟨0,[],[]⟩ y ∧ Good y := by
  intro k
  induction k with
  | zero =>
    exact ⟨0,A [false] [],by omega,
      ⟨⟨0,[],[]⟩,rfl,⟨rfl,zeroEq,sideRefl []⟩⟩,Good.zeroBlank Pair.nil⟩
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
end BB6.Agent32Raw30OneREOneLAR95
