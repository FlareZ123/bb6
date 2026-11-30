import D0CapRestart
namespace BB6.Agent14Holdout11
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- A successful parse carries its exact uniform primitive-step proof.
    Proof fields are erased by compilation. Failure is inconclusive. -/
def CapSem (aug terminal : Bool) (s c x : Nat) : Prop :=
  match aug,terminal with
  | true,false => AugNormal s c x
  | true,true => AugTerminal s c x
  | false,false => PlainNormal s c x
  | false,true => PlainTerminal s c x

structure CapResult (aug : Bool) (s : Nat) where
  terminal : Bool
  clock : Nat
  out : Nat
  sound : CapSem aug terminal s clock out

def an {s c x : Nat} (h : AugNormal s c x) : CapResult true s := ⟨false,c,x,h⟩
def at' {s c x : Nat} (h : AugTerminal s c x) : CapResult true s := ⟨true,c,x,h⟩
def pn {s c x : Nat} (h : PlainNormal s c x) : CapResult false s := ⟨false,c,x,h⟩
def pt {s c x : Nat} (h : PlainTerminal s c x) : CapResult false s := ⟨true,c,x,h⟩

/-- The numeric splitter is untrusted: a successful constructor must
    reconstruct exactly the entire input before its certificate escapes. -/
def capCast {aug : Bool} (s : Nat) {u : Nat} (r : CapResult aug u) : Option (CapResult aug s) :=
  if h : u=s then some (h ▸ r) else none

def leadingOnes (s : Nat) : Nat :=
  if h : s%2=1 then 1+leadingOnes (s/2) else 0
termination_by s
decreasing_by omega

theorem oddPositive (s : Nat) (h : s%2=1) : ∃ a,s=pre 1 a :=
  ⟨s/2,by simp [pre]; omega⟩

/-- Fuel bounds recursive calls, including reparsing the result of a
    short-two carry. It does not bound the machine's primitive steps. -/
def parseCap : (fuel : Nat) → (aug : Bool) → (s : Nat) → Option (CapResult aug s)
  | 0,_,_ => none
  | fuel+1,aug,s =>
    let n := leadingOnes s
    let r := s >>> n
    let m := n/6
    if n=0 ∨ n%2≠0 then none else
    match aug with
    | true =>
      if n%6=4 then
        if r%4=0 then capCast s (an (augFour m (r/4)))
        else if r%4=2 then do
          let q ← parseCap fuel false (r/2)
          match q with
          | ⟨false,_,_,h⟩ => capCast s (at' (augOneGapTerminal m h))
          | ⟨true,_,_,h⟩ => capCast s (an (augOneGapNormal m h))
        else none
      else if n%6=0 then
        if r%8=0 then capCast s (at' (augZeroEnd (m-1) (r/8)))
        else if r%4=2 then do
          let q ← parseCap fuel true (pre 4 (r/2))
          match q with
          | ⟨false,_,_,h⟩ => capCast s (at' (augZeroOneTerminal (m-1) h))
          | ⟨true,_,_,h⟩ => capCast s (an (augZeroOneNormal (m-1) h))
        else if r%8=4 then
          let t := r/4
          let u := t/16
          let restart : Option (CapResult true s) :=
            if ht : t%32=19 ∧ u%2=1 then do
              let q ← parseCap fuel true u
              match q with
              | ⟨true,_,_,_⟩ => none
              | ⟨false,_,x,h⟩ => do
                let v ← parseCap fuel false x
                match v with
                | ⟨false,_,_,g⟩ => capCast s (an (augZeroShortNormal (m-1) (oddPositive u ht.2) h g))
                | ⟨true,_,_,g⟩ => capCast s (at' (augZeroShortTerminal (m-1) (oddPositive u ht.2) h g))
            else none
          match restart with
          | some q => some q
          | none => do
            let q ← parseCap fuel false t
            match q with
            | ⟨false,_,_,h⟩ => capCast s (an (augZeroNormal (m-1) h))
            | ⟨true,_,_,h⟩ => capCast s (at' (augZeroTerminal (m-1) h))
        else none
      else if n%6=2 then
        if r%128=0 then capCast s (at' (augTwoEnd m (r/128)))
        else if r%32=16 then do
          let q ← parseCap fuel true (r/16)
          match q with
          | ⟨false,_,_,h⟩ => capCast s (an (augGapNormal m h))
          | ⟨true,_,_,h⟩ => capCast s (at' (augGapTerminal m h))
        else if ht : (r/4)%2=1 ∧ r%4=0 then do
          let q ← parseCap fuel true (r/4)
          match q with
          | ⟨false,_,_,h⟩ => capCast s (an (augTwoNormal m (oddPositive (r/4) ht.1) h))
          | ⟨true,_,_,h⟩ => capCast s (at' (augTwoTerminal m (oddPositive (r/4) ht.1) h))
        else none
      else none
    | false =>
      if n%6=4 then
        if r%4=0 then capCast s (pn (plainFour m (r/4)))
        else if r%4=2 then do
          let q ← parseCap fuel false (r/2)
          match q with
          | ⟨false,_,_,h⟩ =>
            if m=0 then capCast s (pt (plainFourOneGap h))
            else capCast s (pt (plainOneGapTerminal (m-1) h))
          | ⟨true,_,_,h⟩ =>
            if m=0 then none else capCast s (pn (plainOneGapNormal (m-1) h))
        else none
      else if n%6=0 then
        if r%8=0 then capCast s (pt (plainZeroEnd (m-1) (r/8)))
        else if r%4=2 then do
          let q ← parseCap fuel true (pre 4 (r/2))
          match q with
          | ⟨false,_,_,h⟩ => capCast s (pt (plainZeroOneTerminal (m-1) h))
          | ⟨true,_,_,h⟩ => capCast s (pn (plainZeroOneNormal (m-1) h))
        else if r%8=4 then
          let t := r/4
          let u := t/16
          let restart : Option (CapResult false s) :=
            if ht : t%32=19 ∧ u%2=1 then do
              let q ← parseCap fuel true u
              match q with
              | ⟨true,_,_,_⟩ => none
              | ⟨false,_,x,h⟩ => do
                let v ← parseCap fuel false x
                match v with
                | ⟨false,_,_,g⟩ => capCast s (pn (plainZeroShortNormal (m-1) (oddPositive u ht.2) h g))
                | ⟨true,_,_,g⟩ => capCast s (pt (plainZeroShortTerminal (m-1) (oddPositive u ht.2) h g))
            else none
          match restart with
          | some q => some q
          | none => do
            let q ← parseCap fuel false t
            match q with
            | ⟨false,_,_,h⟩ => capCast s (pn (plainZeroNormal (m-1) h))
            | ⟨true,_,_,h⟩ => capCast s (pt (plainZeroTerminal (m-1) h))
        else none
      else if n%6=2 then
        if m≠0 ∧ r%128=0 then capCast s (pt (plainTwoEnd (m-1) (r/128)))
        else if m≠0 ∧ r%32=16 then do
          let q ← parseCap fuel true (r/16)
          match q with
          | ⟨false,_,_,h⟩ => capCast s (pn (plainGapNormal (m-1) h))
          | ⟨true,_,_,h⟩ => capCast s (pt (plainGapTerminal (m-1) h))
        else if ht : (r/4)%2=1 ∧ r%4=0 then do
          let q ← parseCap fuel true (r/4)
          match q with
          | ⟨false,_,_,h⟩ =>
            if m=0 then none else capCast s (pn (plainTwoNormal (m-1) (oddPositive (r/4) ht.1) h))
          | ⟨true,_,_,h⟩ =>
            if m=0 then capCast s (pt (plainShortTerminal (oddPositive (r/4) ht.1) h))
            else capCast s (pt (plainTwoTerminal (m-1) (oddPositive (r/4) ht.1) h))
        else none
      else none

/-- The paired marker-five return, with a proof for each successful
    parse. The terminal form requires a two-zero gap after marker 13. -/
structure FiveReturn (s : Nat) where
  clock : Nat
  out : Nat
  positive : 0<clock
  sound : nrun clock (d0 0 (pre 5 (4*s))) = some (d0 0 (pre 5 (4*out)))

def certifiedFive (fuel s : Nat) : Option (FiveReturn s) :=
  if hs : s%2=1 then do
    let q ← parseCap fuel true s
    match q with
    | ⟨false,c,x,h⟩ =>
      some ⟨c+84,16*x+15,by omega,by
        rw [show c+84=(c+30)+54 by omega,nrun_add,emptyLeftCapNormal (oddPositive s hs) h,Option.bind_some]
        simpa only [Nat.mul_zero,Nat.zero_add,push111100] using emptyLeftSeven 0 x⟩
    | ⟨true,c,x,h⟩ =>
      if hx : x%4=0 then
        some ⟨c+152,push111100 1 (16*(x/4)+15),by omega,by
          rw [show c+152=(c+64)+88 by omega,nrun_add,emptyLeftCapTerminal (oddPositive s hs) h,Option.bind_some]
          have g := emptyLeftSeven 1 (x/4)
          have he : pre 13 x=pre (6*1+7) (4*(x/4)) := by
            have h : x=4*(x/4) := by omega
            congr 1
          rw [←he] at g
          simpa only [show 34*1+54=88 by decide] using g⟩
      else none
  else none

/-- Seed is the actual blank-start machine, not an arbitrary tape. -/
theorem fiveSeed : nrun 77 blankN = some (d0 0 (pre 5 (4*15))) := by decide

/-- A closed language for the certified paired-return map suffices for
    the original blank-start nonhalting problem. No finite replay alone
    can supply this hypothesis. -/
theorem fiveInvariant (P : Nat → Prop) (seed : P 15)
    (closed : ∀ s, P s → ∃ q : FiveReturn s, P q.out) :
    ∀ n, nrun n blankN ≠ none := by
  have reach : ∀ k, ∃ t s, k≤t ∧ P s ∧ nrun t blankN = some (d0 0 (pre 5 (4*s))) := by
    intro k
    induction k with
    | zero => exact ⟨77,15,by omega,seed,fiveSeed⟩
    | succ k ih =>
      obtain ⟨t,s,ht,hp,hr⟩ := ih
      obtain ⟨q,hq⟩ := closed s hp
      exact ⟨t+q.clock,q.out,by have := q.positive; omega,hq,by rw [nrun_add,hr,Option.bind_some,q.sound]⟩
  intro n hn
  obtain ⟨t,s,ht,hp,hr⟩ := reach n
  rw [show t=n+(t-n) by omega,nrun_add,hn] at hr
  contradiction

#print axioms fiveSeed
#print axioms fiveInvariant
#print axioms certifiedFive
end BB6.Agent14Holdout11
