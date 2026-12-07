import Raw55X0LE0LASection
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55X1LE0LF415
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent25Raw55Section
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

/-- Return from a protected A left anchor to E just outside it. -/
def R (x y : List Bool) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ L : List Bool,
    run0 table k ⟨0,false::true::L,x⟩ = some ⟨4,L,y⟩

def pack (x : List Bool) : List Bool := true::false::false::x
def wrap : Nat → List Bool → List Bool
  | 0,x => x
  | n+1,x => pack (wrap n x)

theorem lift_pack {x y : List Bool} (h : R x y) : R (pack x) (pack y) := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨3+k+3,by omega,?_⟩
  intro L
  have h1 : run0 table 3 ⟨0,false::true::L,pack x⟩ =
      some ⟨0,false::true::false::true::true::L,x⟩ := by rfl
  have h2 := h (false::true::true::L)
  have h3 : run0 table 3 ⟨4,false::true::true::L,y⟩ =
      some ⟨4,L,pack y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem safe_pack (n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (pack x) :=
  safe_map R R pack (fun _ _ hxy => lift_pack hxy) n x h

theorem safe_wrap (k n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (wrap k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact safe_pack _ _ ih

/-- A jump forgets any new, independently protected 100 packets.
    Their exact transport is justified by lift_pack. -/
def Jump : Nat → List Bool → List Bool → Prop
  | 0,x,y => x=y
  | n+1,x,z => ∃ k y, R x (wrap k y) ∧ Jump n y z

theorem safe_jump (a n : Nat) (x y : List Bool)
    (h : Jump a x y) (hs : Safe R n y) : Safe R (a+n) x := by
  induction a generalizing x with
  | zero =>
    change x=y at h
    subst x
    simpa only [Nat.zero_add] using hs
  | succ a ih =>
    obtain ⟨k,z,hxz,hzy⟩ := h
    have hh := safe_wrap k (a+n) z (ih z hzy)
    rw [show (a+1)+n=a+n+1 by omega]
    exact ⟨wrap k z,hxz,hh⟩

def w0 : List Bool := [true,true,true,true,true,true,false,false,true]
def w1 : List Bool := [false,true,true,true,true,false,false,true]
def w2 : List Bool := [true,true,true,false,false,true,true,false,false,true]
def w3 : List Bool := [false,true,false,false,true,true,false,false,true]
def w4 : List Bool := [true,true,false,false,true,false,true,true,false,false,true]
def w5 : List Bool := [false,false,false,true,false,true,true,false,false,true]
def w6 : List Bool := [true,true,true,false,true,true,false,false,true]
def w7 : List Bool := [false,true,false,true,true,false,false,true]
def w8 : List Bool := [true,true,false,false,true,true,true,false,false,true]
def w9 : List Bool := [false,false,false,true,true,true,false,false,true]
def w10 : List Bool := [true,true,true,true,true,false,false,true]
def w11 : List Bool := [false,true,true,true,false,false,true]
def w12 : List Bool := [true,true,true,false,false,true,false,false,true]
def w13 : List Bool := [false,true,false,false,true,false,false,true]
def w14 : List Bool := [true,true,false,false,true,false,true,false,false,true]
def w15 : List Bool := [false,false,false,true,false,true,false,false,true]
def w16 : List Bool := [true,true,true,false,true,false,false,true]
def w17 : List Bool := [false,true,false,true,false,false,true]
def w18 : List Bool := [true,true,false,false,true,true,false,false,true]
def w19 : List Bool := [false,false,false,true,true,false,false,true]
def w20 : List Bool := [true,true,true,true,false,false,true]
def w21 : List Bool := [false,true,true,false,false,true]

theorem edge0 : R w0 (wrap 1 w1) := ⟨6,by decide,by intro L; rfl⟩
theorem edge1 : R w1 (wrap 0 w2) := ⟨10,by decide,by intro L; rfl⟩
theorem edge2 : R w2 (wrap 1 w3) := ⟨6,by decide,by intro L; rfl⟩
theorem edge3 : R w3 (wrap 0 w4) := ⟨10,by decide,by intro L; rfl⟩
theorem edge4 : R w4 (wrap 1 w5) := ⟨6,by decide,by intro L; rfl⟩
theorem edge5 : R w5 (wrap 1 w6) := ⟨10,by decide,by intro L; rfl⟩
theorem edge6 : R w6 (wrap 1 w7) := ⟨6,by decide,by intro L; rfl⟩
theorem edge7 : R w7 (wrap 0 w8) := ⟨10,by decide,by intro L; rfl⟩
theorem edge8 : R w8 (wrap 1 w9) := ⟨6,by decide,by intro L; rfl⟩
theorem edge9 : R w9 (wrap 1 w10) := ⟨10,by decide,by intro L; rfl⟩
theorem edge10 : R w10 (wrap 1 w11) := ⟨6,by decide,by intro L; rfl⟩
theorem edge11 : R w11 (wrap 0 w12) := ⟨10,by decide,by intro L; rfl⟩
theorem edge12 : R w12 (wrap 1 w13) := ⟨6,by decide,by intro L; rfl⟩
theorem edge13 : R w13 (wrap 0 w14) := ⟨10,by decide,by intro L; rfl⟩
theorem edge14 : R w14 (wrap 1 w15) := ⟨6,by decide,by intro L; rfl⟩
theorem edge15 : R w15 (wrap 1 w16) := ⟨10,by decide,by intro L; rfl⟩
theorem edge16 : R w16 (wrap 1 w17) := ⟨6,by decide,by intro L; rfl⟩
theorem edge17 : R w17 (wrap 0 w18) := ⟨10,by decide,by intro L; rfl⟩
theorem edge18 : R w18 (wrap 1 w19) := ⟨6,by decide,by intro L; rfl⟩
theorem edge19 : R w19 (wrap 1 w20) := ⟨10,by decide,by intro L; rfl⟩
theorem edge20 : R w20 (wrap 1 w21) := ⟨6,by decide,by intro L; rfl⟩
theorem edge21 : R w21 (wrap 0 w0) := ⟨20,by decide,by intro L; rfl⟩

theorem cycle_jump : Jump 22 w0 w0 :=
  ⟨1,w1,edge0,
   0,w2,edge1,
   1,w3,edge2,
   0,w4,edge3,
   1,w5,edge4,
   1,w6,edge5,
   1,w7,edge6,
   0,w8,edge7,
   1,w9,edge8,
   1,w10,edge9,
   1,w11,edge10,
   0,w12,edge11,
   1,w13,edge12,
   0,w14,edge13,
   1,w15,edge14,
   1,w16,edge15,
   1,w17,edge16,
   0,w18,edge17,
   1,w19,edge18,
   1,w20,edge19,
   1,w21,edge20,
   0,w0,edge21,rfl⟩

theorem safe_cycle (n : Nat) : Safe R n w0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have h := safe_jump 22 n w0 w0 cycle_jump ih
    exact safe_mono R _ _ _ (by omega) h

def seedWord : List Bool := wrap 38 w0

theorem safe_seed (n : Nat) : Safe R n seedWord :=
  safe_wrap 38 n w0 (safe_cycle n)

def frame (x : List Bool) : Z0 := ⟨0,[false,true],x⟩
theorem seed : run0 table 6797 ⟨0,[],[]⟩ = some (frame seedWord) := by rfl

theorem ret_run {x y : List Bool} (hxy : R x y) :
    ∃ k, 0 < k ∧ run0 table k (frame x) = some (frame y) := by
  obtain ⟨k,hk,h⟩ := hxy
  have h1 : run0 table k (frame x) = some ⟨4,[],y⟩ := h []
  have h2 : run0 table 2 ⟨4,[],y⟩ = some (frame y) := by rfl
  exact ⟨k+2,by omega,join0 h1 h2⟩

theorem safe_run (n : Nat) (x : List Bool) (h : Safe R n x) :
    ∃ k, n ≤ k ∧ ∃ y, run0 table k (frame x) = some (frame y) := by
  induction n generalizing x with
  | zero => exact ⟨0,by omega,x,rfl⟩
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    obtain ⟨k,hk,hr⟩ := ret_run hxy
    obtain ⟨j,hj,z,hz⟩ := ih y hy
    exact ⟨k+j,by omega,z,join0 hr hz⟩

open BB6Coverage.Agent50Zipper

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨k,hk,y,hr⟩ := safe_run n seedWord (safe_seed n)
  have hh := join0 seed hr
  have hz : (zrun table (6797+k) BB6Coverage.Agent31Pump.start).map project =
      some (frame y) :=
    (run_project table (6797+k) BB6Coverage.Agent31Pump.start).trans hh
  cases h : zrun table (6797+k) BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm (6797+k) BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show 6797+k=n+(6797+k-n) by omega,run_append] at H
    cases he : run m n blank with
    | none =>
      change (run m n blank).bind (run m (6797+k-n)) = some (embed z) at H
      rw [he] at H
      contradiction
    | some c => rfl

open BB6.Agent13BlankDelay
theorem weighted_codes : Cover (WeightedBound 0) table :=
  Cover.leaf _ (fun m hm => weighted_never 0 m (never m hm))

#print axioms lift_pack
#print axioms cycle_jump
#print axioms safe_seed
#print axioms never
#print axioms weighted_codes
end BB6.Agent9Raw55X1LE0LF415
