import Raw55X0LE0LASection
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55X1LE1LB102
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent25Raw55Section
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def R (x y : List Bool) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ L : List Bool,
    run0 table k ⟨0,true::true::true::L,true::false::x⟩ =
      some ⟨1,L,false::false::false::y⟩

def pack (x : List Bool) : List Bool := true::true::true::false::x
def wrap : Nat → List Bool → List Bool
  | 0,x => x
  | n+1,x => pack (wrap n x)

theorem lift_pack {x y : List Bool} (h : R x y) : R (pack x) (pack y) := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨8+k+10,by omega,?_⟩
  intro L
  have h1 : run0 table 8 ⟨0,true::true::true::L,true::false::pack x⟩ =
      some ⟨0,true::true::true::false::true::true::true::L,true::false::x⟩ := by rfl
  have h2 := h (false::true::true::true::L)
  have h3 : run0 table 10 ⟨1,false::true::true::true::L,false::false::false::y⟩ =
      some ⟨1,L,false::false::false::pack y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem safe_pack (n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (pack x) :=
  safe_map R R pack (fun _ _ hxy => lift_pack hxy) n x h

theorem safe_wrap (k n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (wrap k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact safe_pack _ _ ih

def ones : List Bool := [true,true,true]
def tail (n : Nat) : List Bool := rep ones n
def a (n : Nat) : List Bool := [true,true,true,true,true,true,false,false,false,false,false,false,false,false] ++ tail n
def b (n : Nat) : List Bool := [true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false] ++ tail n
def c (n : Nat) : List Bool := [true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,false] ++ tail n

theorem phaseA (n : Nat) : R (a n) (b n) :=
  ⟨65,by decide,by intro L; rfl⟩
theorem phaseB (n : Nat) : R (b n) (c n) :=
  ⟨29,by decide,by intro L; rfl⟩

def L0 : List Bool := [true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true]

theorem scan (L Rr : List Bool) :
    run0 table 3 ⟨0,[true]++L,ones++Rr⟩ =
      some ⟨0,[true]++[true,false,true]++L,Rr⟩ := by rfl

theorem rewind (L Rr : List Bool) :
    run0 table 9 ⟨1,[true,true,false]++L,Rr⟩ =
      some ⟨1,L,ones++Rr⟩ := by rfl

theorem tail_comm (n : Nat) :
    [true,true] ++ tail n = tail n ++ [true,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true,true] ++ ones ++ tail n = (ones ++ tail n) ++ [true,true]
    calc
      _ = ones ++ ([true,true] ++ tail n) := by rfl
      _ = ones ++ (tail n ++ [true,true]) := by rw [ih]
      _ = _ := by simp only [List.append_assoc]

theorem phaseC (n : Nat) : R (c n) (pack (a (n+2))) := by
  refine ⟨42+3*n+11+9*(n+1)+39,by omega,?_⟩
  intro L
  have h1 : run0 table 42 ⟨0,true::true::true::L,true::false::c n⟩ =
      some ⟨0,L0++L,[true,true]++tail n⟩ := by rfl
  have h2 := sweepR table 0 [true] [] ones [true,false,true] 3 scan n (L0.tail++L) [true,true]
  have h2' : run0 table (3*n) ⟨0,L0++L,[true,true]++tail n⟩ =
      some ⟨0,[true]++rep [true,false,true] n++L0.tail++L,[true,true]⟩ := by
    rw [tail_comm,show L0++L=[true]++(L0.tail++L) by rfl]
    simpa only [List.nil_append,List.append_assoc,tail] using h2
  have cap (K : List Bool) : run0 table 11 ⟨0,true::K,[true,true]⟩ =
      some ⟨1,true::true::false::true::K,[true,true,true]⟩ := by rfl
  have h3 := cap (rep [true,false,true] n++L0.tail++L)
  have h3' : run0 table 11 ⟨0,[true]++rep [true,false,true] n++L0.tail++L,[true,true]⟩ =
      some ⟨1,rep [true,true,false] (n+1)++L0++L,ones⟩ := by
    have hh := rotate true [true,false] n
    change [true] ++ rep [true,false,true] n =
      rep [true,true,false] n ++ [true] at hh
    have hout :
        true::true::false::true::(rep [true,false,true] n++L0.tail++L) =
          rep [true,true,false] (n+1)++L0++L := by
      calc
        _ = [true,true,false]++(([true]++rep [true,false,true] n)++(L0.tail++L)) := by
          simp only [List.append_assoc]; rfl
        _ = _ := by rw [hh]; simp only [rep,List.append_assoc]; rfl
    rw [hout] at h3
    exact h3
  have h4 := sweepL table 1 [] [] [true,true,false] ones 9 rewind (n+1) (L0++L) ones
  have h4' : run0 table (9*(n+1)) ⟨1,rep [true,true,false] (n+1)++L0++L,ones⟩ =
      some ⟨1,L0++L,tail (n+2)⟩ := by
    have he : rep ones (n+1) ++ ones = tail (n+2) := by
      rw [rep_snoc]
      rfl
    simpa only [List.nil_append,List.append_assoc,he] using h4
  have h5 : run0 table 39 ⟨1,L0++L,tail (n+2)⟩ =
      some ⟨1,L,false::false::false::pack (a (n+2))⟩ := by rfl
  exact join0 (join0 (join0 (join0 h1 h2') h3') h4') h5

theorem safe_a (k n : Nat) : Safe R k (a n) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    have h := safe_pack k (a (n+2)) (ih (n+2))
    have h3 : Safe R (k+3) (a n) := ⟨b n,phaseA n,c n,phaseB n,pack (a (n+2)),phaseC n,h⟩
    exact safe_mono R _ _ _ (by omega) h3

def seedWord : List Bool := wrap 2 (a 2)
theorem safe_seed (n : Nat) : Safe R n seedWord :=
  safe_wrap 2 n (a 2) (safe_a n 2)

def frame (x : List Bool) : Z0 := ⟨0,[true,true,true],true::false::x⟩
theorem seed : run0 table 363 ⟨0,[],[]⟩ = some (frame seedWord) := by rfl

theorem ret_run {x y : List Bool} (hxy : R x y) :
    ∃ k, 0 < k ∧ run0 table k (frame x) = some (frame y) := by
  obtain ⟨k,hk,h⟩ := hxy
  have h1 : run0 table k (frame x) = some ⟨1,[],false::false::false::y⟩ := h []
  have h2 : run0 table 9 ⟨1,[],false::false::false::y⟩ = some (frame y) := by rfl
  exact ⟨k+9,by omega,join0 h1 h2⟩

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
  have hz : (zrun table (363+k) BB6Coverage.Agent31Pump.start).map project =
      some (frame y) :=
    (run_project table (363+k) BB6Coverage.Agent31Pump.start).trans hh
  cases h : zrun table (363+k) BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm (363+k) BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show 363+k=n+(363+k-n) by omega,run_append] at H
    cases he : run m n blank with
    | none =>
      change (run m n blank).bind (run m (363+k-n)) = some (embed z) at H
      rw [he] at H
      contradiction
    | some c => rfl

open BB6.Agent13BlankDelay
theorem weighted_codes : Cover (WeightedBound 0) table :=
  Cover.leaf _ (fun m hm => weighted_never 0 m (never m hm))

#print axioms phaseC
#print axioms safe_a
#print axioms never
#print axioms weighted_codes
end BB6.Agent9Raw55X1LE1LB102
