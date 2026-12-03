import Raw132LDRunBridge
import Agent46CanonicalCut
namespace BB6.Agent46Raw132LCDual
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132LDRunBridge (bits Equiv equiv_refl equiv_symm equiv_trans equiv_run bits_head_eq bits_tail_eq)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := FAR.fromCodes [7,22,11,5,13,3,17,16,10,24,2,20]
def O (n : Nat) : List Bool := List.replicate n true
def Zs (n : Nat) : List Bool := List.replicate n false
def encL : List Bool → List Bool
  | [] => []
  | b::w => false::b::encL w
def encR : List Bool → List Bool
  | [] => []
  | b::w => false::false::b::encR w
def H (w : List Bool) : Z0 := ⟨0,false::encL w,true::false::false::encR w⟩
def J (w : List Bool) : Z0 := ⟨0,true::encL w,true::false::true::encR w⟩

theorem h_to_j (w : List Bool) : ∃ z, run0 table 16 (H w) = some z ∧ Equiv z (J w) := by
  cases w with
  | nil => exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩
  | cons b w => exact ⟨_,rfl,equiv_refl _⟩

theorem ones_snoc (n : Nat) (R : List Bool) : O n ++ true::R = O (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::(O n ++ true::R) = true::(O (n+1) ++ R)
    rw [ih]
theorem zeros_snoc (n : Nat) (R : List Bool) : Zs n ++ false::R = Zs (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::(Zs n ++ false::R) = false::(Zs (n+1) ++ R)
    rw [ih]

def pairs : Nat → List Bool
  | 0 => []
  | k+1 => false::true::pairs k
def triples : Nat → List Bool
  | 0 => []
  | k+1 => false::false::true::triples k

theorem encL_ones (k : Nat) (w : List Bool) : encL (O k++w) = pairs k++encL w := by
  induction k with
  | zero => rfl
  | succ k ih => change false::true::encL (O k++w) = false::true::(pairs k++encL w); rw [ih]
theorem encR_ones (k : Nat) (w : List Bool) : encR (O k++w) = triples k++encR w := by
  induction k with
  | zero => rfl
  | succ k ih => change false::false::true::encR (O k++w) = false::false::true::(triples k++encR w); rw [ih]
theorem encL_zeros (k : Nat) (w : List Bool) : encL (Zs k++w) = Zs (2*k)++encL w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    change false::false::encL (Zs k++w) = false::false::(Zs (2*k)++encL w)
    rw [ih]
theorem encR_zeros (k : Nat) (w : List Bool) : encR (Zs k++w) = Zs (3*k)++encR w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega]
    change false::false::false::encR (Zs k++w) = false::false::false::(Zs (3*k)++encR w)
    rw [ih]

theorem carry_one (b : Bool) (L R : List Bool) : run0 table 2 ⟨0,true::false::b::L,R⟩ = some ⟨0,b::L,true::true::R⟩ := by rfl

theorem left_scan (k : Nat) (L R : List Bool) :
    run0 table (2*k+2) ⟨0,true::(pairs k++false::false::L),R⟩ =
      some ⟨0,false::L,O (2*k+2)++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (carry_one true (pairs k++false::false::L) R) (ih (true::true::R))
    rw [ones_snoc (2*k+2) (true::R),ones_snoc (2*k+2+1) R] at h
    rw [show 2*(k+1)+2=2+(2*k+2) by omega,show 2*k+2+1+1=2+(2*k+2) by omega] at *
    exact h

theorem a_set (L R : List Bool) : run0 table 1 ⟨0,false::L,true::R⟩ = some ⟨1,true::true::L,R⟩ := by rfl

theorem b_clear (n : Nat) (L R : List Bool) :
    run0 table (n+1) ⟨1,true::L,O n++false::R⟩ = some ⟨1,false::(Zs (n+1)++L),R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 1 ⟨1,true::L,true::(O n++false::R)⟩ = some ⟨1,true::false::L,O n++false::R⟩ := by rfl
    have g := join0 h (ih (false::L))
    rw [zeros_snoc (n+1) L] at g
    rw [show 1+(n+1)=n+1+1 by omega] at g
    exact g

theorem left_finish (L R : List Bool) : run0 table 2 ⟨1,false::L,true::false::R⟩ = some ⟨0,false::true::true::L,R⟩ := by rfl

theorem right_one (L R : List Bool) : run0 table 3 ⟨0,false::L,false::true::false::R⟩ = some ⟨0,false::true::true::true::L,R⟩ := by rfl

theorem right_scan (k : Nat) (L R : List Bool) :
    run0 table (3*k) ⟨0,false::L,(triples k++[false,false,false]++R).tail⟩ =
      some ⟨0,false::(O (3*k)++L),false::false::R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := right_one L ((triples k++[false,false,false]++R).tail)
    have e : (triples k++[false,false,false]++R) = false::(triples k++[false,false,false]++R).tail := by
      cases k <;> rfl
    have g := join0 h (ih (true::true::true::L))
    rw [ones_snoc (3*k) (true::true::L),ones_snoc (3*k+1) (true::L),ones_snoc (3*k+1+1) L] at g
    rw [show 3*(k+1)=3+3*k by omega,show 3*k+1+1+1=3+3*k by omega] at *
    change run0 table (3+3*k) ⟨0,false::L,false::true::(triples k++[false,false,false]++R)⟩ = _
    rw [e]
    exact g

theorem right_turn (b : Bool) (L R : List Bool) :
    run0 table 13 ⟨0,false::L,false::false::false::false::b::R⟩ =
      some ⟨5,true::true::L,true::false::false::b::R⟩ := by rfl

theorem f_clear_one (L R : List Bool) : run0 table 1 ⟨5,true::L,R⟩ = some ⟨5,L,false::R⟩ := by rfl

theorem f_clear (n : Nat) (L R : List Bool) : run0 table n ⟨5,O n++L,R⟩ = some ⟨5,L,Zs n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (f_clear_one (O n++L) R) (ih (false::R))
    rw [zeros_snoc n R,show 1+n=n+1 by omega] at h
    exact h

theorem f_finish (L R : List Bool) : run0 table 1 ⟨5,false::false::L,R⟩ = some ⟨0,false::L,true::R⟩ := by rfl

theorem increment (k : Nat) (b : Bool) (w : List Bool) :
    run0 table (26+10*k) (J (O k++false::b::w)) = some (H (Zs k++true::b::w)) := by
  let L := encL (b::w)
  let R := encR w
  have h := left_scan k L (true::false::true::(triples k++false::false::false::false::false::b::R))
  have e : O (2*k+2) ++ true::false::true::(triples k++false::false::false::false::false::b::R) =
      true::(O (2*k+2)++false::true::(triples k++false::false::false::false::false::b::R)) := by
    rw [ones_snoc (2*k+2) (false::true::(triples k++false::false::false::false::false::b::R))]; rfl
  rw [e] at h
  have h := join0 h (a_set L (O (2*k+2)++false::true::(triples k++false::false::false::false::false::b::R)))
  have h := join0 h (b_clear (2*k+2) (true::L) (true::(triples k++false::false::false::false::false::b::R)))
  have er : triples k ++ false::false::false::false::false::b::R = false::(triples k++[false,false,false]++false::false::b::R).tail := by simp only [List.append_assoc]; cases k <;> rfl
  rw [er] at h
  have h := join0 h (left_finish (Zs (2*k+2+1)++true::L) (triples k++[false,false,false]++false::false::b::R).tail)
  have h := join0 h (right_scan k (true::true::(Zs (2*k+2+1)++true::L)) (false::false::b::R))
  have h := join0 h (right_turn b (O (3*k)++true::true::(Zs (2*k+2+1)++true::L)) R)
  have el : true::true::(O (3*k)++true::true::(Zs (2*k+2+1)++true::L)) =
      O (3*k+4)++(Zs (2*k+2+1)++true::L) := by
    rw [ones_snoc (3*k) (true::(Zs (2*k+2+1)++true::L)),ones_snoc (3*k+1) (Zs (2*k+2+1)++true::L)]
    rfl
  rw [el] at h
  have h := join0 h (f_clear (3*k+4) (Zs (2*k+2+1)++true::L) (true::false::false::b::R))
  have ez : Zs (2*k+2+1)++true::L = false::false::(Zs (2*k)++false::true::L) := by
    rw [zeros_snoc (2*k) (true::L)]; rfl
  rw [ez] at h
  have h := join0 h (f_finish (Zs (2*k)++false::true::L) (Zs (3*k+4)++true::false::false::b::R))
  rw [show 2*k+2+1+(2*k+2+1)+2+3*k+13+(3*k+4)+1=26+10*k by omega] at h
  unfold J H
  rw [encL_ones,encR_ones,encL_zeros,encR_zeros]
  have e0 : triples k++encR (false::b::w) = triples k++false::false::false::false::false::b::R := by rfl
  have e1 : Zs (3*k+4)++true::false::false::b::R = false::false::(Zs (3*k)++false::false::true::false::false::b::R) := by
    rw [zeros_snoc (3*k) (false::true::false::false::b::R),zeros_snoc (3*k+1) (true::false::false::b::R)]
    rfl
  rw [e0]
  rw [← er,e1] at h
  exact h

theorem encL_pad (w : List Bool) : bits (encL (w++[false,false])) = bits (encL w) := by
  induction w with
  | nil => rfl
  | cons b w ih => change bits (false::b::encL (w++[false,false])) = bits (false::b::encL w); simp only [bits,ih]
theorem encR_pad (w : List Bool) : bits (encR (w++[false,false])) = bits (encR w) := by
  induction w with
  | nil => rfl
  | cons b w ih => change bits (false::false::b::encR (w++[false,false])) = bits (false::false::b::encR w); simp only [bits,ih]
theorem J_pad (w : List Bool) : Equiv (J (w++[false,false])) (J w) := by
  refine ⟨rfl,?_,?_⟩
  · change bits (true::encL (w++[false,false])) = bits (true::encL w)
    simp only [bits,encL_pad]
  · change bits (true::false::true::encR (w++[false,false])) = bits (true::false::true::encR w)
    simp only [bits,encR_pad]

theorem first_zero (w : List Bool) : ∃ k b rest, w++[false,false] = O k++false::b::rest := by
  induction w with
  | nil => exact ⟨0,false,[],rfl⟩
  | cons b w ih =>
    cases b with
    | false =>
      cases w with
      | nil => exact ⟨0,false,[false],rfl⟩
      | cons c w => exact ⟨0,c,w++[false,false],rfl⟩
    | true =>
      obtain ⟨k,c,r,h⟩ := ih
      exact ⟨k+1,c,r,congrArg (List.cons true) h⟩

theorem returnAll (w : List Bool) : ∃ (n : Nat) (u : List Bool) (z : Z0), 0<n ∧ run0 table n (H w) = some z ∧ Equiv z (H u) := by
  obtain ⟨z,hj,he⟩ := h_to_j w
  obtain ⟨k,b,r,hs⟩ := first_zero w
  have h := increment k b r
  rw [← hs] at h
  obtain ⟨z',hr,he'⟩ := equiv_run table _ (equiv_trans (J_pad w) (equiv_symm he)) h
  exact ⟨16+(26+10*k),Zs k++true::b::r,z',by omega,join0 hj hr,equiv_symm he'⟩

theorem entry : ∃ z, run0 table 52 ⟨0,[],[]⟩ = some z ∧ Equiv z (H [true]) := by
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩
theorem live (k : Nat) : ∃ (t : Nat) (w : List Bool) (z : Z0), k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Equiv z (H w) := by
  induction k with
  | zero =>
    obtain ⟨z,hr,he⟩ := entry
    exact ⟨52,[true],z,by omega,hr,he⟩
  | succ k ih =>
    obtain ⟨t,w,z,ht,hr,he⟩ := ih
    obtain ⟨n,u,z',hn,hr',he'⟩ := returnAll w
    obtain ⟨z'',hr'',he''⟩ := equiv_run table n (equiv_symm he) hr'
    exact ⟨t+n,u,z'',by omega,join0 hr hr'',equiv_trans (equiv_symm he'') he'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,z,ht,hr,_⟩ := live n
  have hz : (zrun table t start).map project = some z := (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound table m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed zz) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never m hm)

#print axioms increment
#print axioms cover
end BB6.Agent46Raw132LCDual
