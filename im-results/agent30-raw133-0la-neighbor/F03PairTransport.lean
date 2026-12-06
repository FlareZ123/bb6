import F03PairBridge
import F03PairSegment

namespace BB6.Agent30F03Transport
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent30F03Pair BB6.Agent30F03Segment

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def variant (b : Bool) : PartialMachine := if b then p1 else p0

def Pos (b : Bool) (a c : Z0) : Prop :=
  ∃ k, 0 < k ∧ run0 (variant b) k a = some c

theorem pos_of {b : Bool} {a c : Z0} {k : Nat}
    (hk : 0 < k) (h : run0 (variant b) k a = some c) : Pos b a c :=
  ⟨k,hk,h⟩

theorem pos_join {b : Bool} {a c d : Z0} (h : Pos b a c) (g : Pos b c d) :
    Pos b a d := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨j,hj,g⟩ := g
  exact ⟨k+j,by omega,join0 h g⟩

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def ones (n : Nat) : List Bool := List.replicate n true
def zeros (n : Nat) : List Bool := List.replicate n false

theorem ones_rep (n : Nat) : rep [true] n = ones n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,ones,List.replicate_succ,List.cons_append,List.nil_append] at *
    rw [ih]

theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [ones,List.replicate_succ,List.cons_append] at *
    rw [ih]

theorem incr10 (b : Bool) (L R : List Bool) :
    run0 (variant b) 7 (A ([true,false,true]++L) (false::R)) =
      some (A ([true,false]++L) (false::true::R)) := by
  cases b <;> rfl

theorem incr11 (b : Bool) (L R : List Bool) :
    run0 (variant b) 7 (A ([true,true,true]++L) (false::R)) =
      some (A ([true,false]++L) (false::true::R)) := by
  cases b <;> rfl

theorem pop100 (b : Bool) (L R : List Bool) :
    run0 (variant b) 5 (A ([true,false,false]++L) (false::R)) =
      some (A L ([false,true,false,false]++R)) := by
  cases b <;> rfl

theorem pop1100 (b : Bool) (L R : List Bool) :
    run0 (variant b) 4 (A ([true,true,false,false]++L) (false::R)) =
      some (A L ([false,true,false,false,false]++R)) := by
  cases b <;> rfl

theorem incs (b : Bool) (j : Nat) (L R : List Bool) :
    run0 (variant b) (7*j) (A ([true,false]++ones j++L) (false::R)) =
      some (A ([true,false]++L) (false::ones j++R)) := by
  have h := sweepL (variant b) 0 [true,false] [false] [true] [true] 7
    (fun L R => incr10 b L R) j L R
  simpa only [A,ones_rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem group10 (b : Bool) (j m : Nat) (L R : List Bool) :
    Pos b (A ([true,false]++ones j++false::L) (false::ones m++R))
      (A L ([false,true,false,false]++ones (m+j)++R)) := by
  have h1 := incs b j (false::L) (ones m++R)
  have h2 := pop100 b L (ones j++(ones m++R))
  have h := join0 h1 h2
  rw [← List.append_assoc (ones j) (ones m) R,← ones_add, Nat.add_comm j m] at h
  exact ⟨7*j+5,by omega,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h⟩

theorem group11 (b : Bool) (j m : Nat) (L R : List Bool) :
    Pos b (A ([true,true,true]++ones j++false::L) (false::ones m++R))
      (A L ([false,true,false,false]++ones (m+j+1)++R)) := by
  have h1 := incr11 b (ones j++false::L) (ones m++R)
  have h2 := group10 b j (m+1) L R
  have h1' : Pos b (A ([true,true,true]++ones j++false::L) (false::ones m++R))
      (A ([true,false]++ones j++false::L) (false::ones (m+1)++R)) :=
    ⟨7,by omega,by simpa only [ones,List.replicate_succ,List.cons_append,List.append_assoc,List.nil_append] using h1⟩
  rw [show m+1+j=m+j+1 by omega] at h2
  exact pos_join h1' h2

/-- B's scanned cell is the head of R, with implicit zero padding. -/
def front (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩

theorem beginScan (b : Bool) (L R : List Bool) :
    run0 (variant b) 3 (A (false::L) (false::true::R)) =
      some (front ([false,true,true]++L) R) := by
  cases b <;> rfl

def eraseCost (b : Bool) : Nat := if b then 3 else 1

theorem erase1 (b : Bool) (L R : List Bool) :
    run0 (variant b) (eraseCost b) (front (false::L) (true::R)) =
      some (front (false::false::L) R) := by
  cases b <;> rfl

theorem erase (b : Bool) (n : Nat) (L R : List Bool) :
    run0 (variant b) (eraseCost b*n) (front (false::L) (ones n++R)) =
      some (front (zeros (n+1)++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := erase1 b L (ones n++R)
    have h2 := ih (false::L)
    have h := join0 h1 h2
    rw [Nat.mul_succ, Nat.add_comm (eraseCost b*n) (eraseCost b)]
    rw [show zeros (n+1+1)++L = zeros (n+1)++false::L by
      rw [zeros,zeros,List.replicate_succ',List.append_assoc]; rfl]
    simpa only [ones,List.replicate_succ,List.cons_append] using h

theorem enterBlock (b : Bool) (L R : List Bool) :
    run0 (variant b) 3 (front L ([false,false,true]++R)) =
      some (front ([false,false,true]++L) R) := by
  cases b <;> rfl

theorem scanBlock (b : Bool) (n : Nat) (L R : List Bool) (hn : 0<n) :
    Pos b (front L ([false,false]++ones n++R))
      (front (zeros (n+1)++true::L) R) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  have h1 := enterBlock b L (ones j++R)
  have h2 := erase b j (false::true::L) R
  have h := join0 h1 h2
  exact ⟨3+eraseCost b*j,by omega,by
    rw [show zeros (j+1+1)++true::L = zeros (j+1)++false::true::L by
      rw [zeros,zeros,List.replicate_succ',List.append_assoc]; rfl]
    simpa only [ones,List.replicate_succ,List.cons_append,List.append_assoc,List.nil_append] using h⟩

def enc : List Nat → List Bool → List Bool
  | [], R => R
  | n::ns,R => [false,false]++ones n++enc ns R

def ex : List Nat → List Bool → List Bool
  | [],L => L
  | n::ns,L => ex ns (B n++L)

def endIn : Option (List Bool) → List Bool
  | none => []
  | some R => [false,false,false]++R

def endOut : Option (List Bool) → List Bool
  | none => [false,true]
  | some R => [false,true]++R

theorem scanEnd (b : Bool) (L : List Bool) (d : Option (List Bool)) :
    Pos b (front L (endIn d)) (A (true::L) (endOut d)) := by
  cases d with
  | none => exact ⟨4,by omega,by cases b <;> rfl⟩
  | some R => exact ⟨4,by omega,by cases b <;> rfl⟩

theorem scanAll (b : Bool) (ns : List Nat) (L : List Bool) (d : Option (List Bool))
    (hpos : ∀ n ∈ ns, 0 < n) :
    Pos b (front L (enc ns (endIn d))) (A (ex ns (true::L)) (endOut d)) := by
  induction ns generalizing L with
  | nil => exact scanEnd b L d
  | cons n ns ih =>
    have h1 := scanBlock b n L (enc ns (endIn d)) (hpos n (by simp))
    have h2 := ih (zeros (n+1)++true::L) (by intro j hj; exact hpos j (by simp [hj]))
    exact pos_join h1 h2

def sect (m : Nat) (ns : List Nat) (d : Option (List Bool)) (W : List Bool) : Z0 :=
  A W (false::ones m++enc ns (endIn d))

theorem baseScan (b : Bool) (ns : List Nat) (d : Option (List Bool)) (X : List Bool)
    (hp : ∀ n ∈ ns, 0<n) :
    Pos b (sect 1 ns d (false::X))
      (A (ex ns ([true,false,true,true]++X)) (endOut d)) := by
  have h1 := beginScan b X (enc ns (endIn d))
  have h2 := scanAll b ns ([false,true,true]++X) d hp
  exact pos_join (pos_of (by decide : 0<3) h1) h2

theorem eval_run (b : Bool) {m : Nat} {W V : List Bool} (h : Eval m W V)
    (hm : 0<m) (ns : List Nat) (d : Option (List Bool))
    (hp : ∀ n ∈ ns, 0<n) :
    Pos b (sect m ns d W) (A (ex ns V) (endOut d)) := by
  induction h generalizing ns d with
  | base X => exact baseScan b ns d X hp
  | ten m j X V h ih =>
    have h1 := group10 b j m X (enc ns (endIn d))
    have h2 := ih (by omega : 0<1) ((m+j)::ns) d (by
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · omega
      · exact hp n hn)
    exact pos_join h1 h2
  | eleven m j X V h ih =>
    have h1 := group11 b j m X (enc ns (endIn d))
    have h2 := ih (by omega : 0<1) ((m+j+1)::ns) d (by
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · omega
      · exact hp n hn)
    exact pos_join h1 h2
  | nest m X V W h g ih1 ih2 =>
    have h1 := pop1100 b X (ones m++enc ns (endIn d))
    have h2 := ih1 (by omega : 0<1) [] (some (ones m++enc ns (endIn d))) (by simp)
    have h3 := ih2 (by omega : 0<m+1) ns d hp
    have h1' : Pos b (sect m ns d ([true,true,false,false]++X))
        (sect 1 [] (some (ones m++enc ns (endIn d))) X) :=
      pos_of (by decide : 0<4) h1
    have h2' : Pos b (sect 1 [] (some (ones m++enc ns (endIn d))) X)
        (sect (m+1) ns d V) := by
      simpa only [sect,A,endOut,ex,ones,List.replicate_succ,List.cons_append,List.nil_append,List.append_assoc] using h2
    exact pos_join (pos_join h1' h2') h3

theorem pos_then_run {b : Bool} {a c d : Z0} {n : Nat}
    (h : Pos b a c) (g : run0 (variant b) n c = some d) : Pos b a d := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k+n,by omega,join0 h g⟩

theorem ex_repeat (k : Nat) (L : List Bool) :
    ex (List.replicate k 1) L = rep [true,false,false] k ++ L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,ex,ih,rep]
    change rep [true,false,false] k ++ ([true,false,false] ++ L) = _
    rw [← List.append_assoc, rep_snoc, List.append_assoc]

theorem enc_repeat (k : Nat) (R : List Bool) :
    enc (List.replicate k 1) R = rep [false,false,true] k ++ R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,enc,ih,rep,List.append_assoc]
    rfl

theorem rot (k : Nat) :
    rep [true,false,false] k ++ [true] = true::rep [false,false,true] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,List.append_assoc,ih,rep]
    rfl

theorem popMany (b : Bool) (k : Nat) (L R : List Bool) :
    run0 (variant b) (5*k) (A (rep [true,false,false] k ++ L) (false::R)) =
      some (A L (false::rep [true,false,false] k ++ R)) := by
  have h := sweepL (variant b) 0 [] [false] [true,false,false] [true,false,false] 5
    (fun L R => pop100 b L R) k L R
  simpa only [A,List.nil_append,List.append_assoc,List.cons_append] using h

def C (k : Nat) (W : List Bool) : Z0 :=
  sect 1 (List.replicate k 1) none (false::false::W)

theorem repeat_pos (k : Nat) : ∀ n ∈ List.replicate k 1, 0<n := by
  intro n hn
  have h := List.eq_of_mem_replicate hn
  omega

theorem C_return (b : Bool) (k : Nat) {W V : List Bool} (h : Eval 1 W V) :
    Pos b (C k W) (C (k+1) V) := by
  have h1 := baseScan b (List.replicate k 1) none (false::W) (repeat_pos k)
  have h1' : Pos b (C k W)
      (A (rep [true,false,false] k ++ ([true,false,true,true,false] ++ W)) [false,true]) := by
    simpa only [C,ex_repeat,endOut,List.append_assoc,List.cons_append,List.nil_append] using h1
  have h2 := popMany b k ([true,false,true,true,false]++W) [true]
  simp only [List.cons_append,rot,List.nil_append] at h2
  have h12 : Pos b (C k W) (A ([true,false,true,true,false]++W) (false::true::rep [false,false,true] k)) :=
    pos_then_run h1' h2
  have h3 := group10 b 2 1 W (rep [false,false,true] k)
  have h3' : Pos b (A ([true,false,true,true,false]++W)
      (false::true::rep [false,false,true] k))
      (sect 1 (3::List.replicate k 1) none W) := by
    simp only [sect,enc,endIn,enc_repeat,List.append_nil,List.append_assoc]
    exact h3
  have h4 := eval_run b h (by omega : 0<1) (3::List.replicate k 1) none (by
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · omega
    · exact repeat_pos k n hn)
  have h4' : Pos b (sect 1 (3::List.replicate k 1) none W)
      (A (rep [true,false,false] (k+1) ++ false::false::V) [false,true]) := by
    rw [ex,ex_repeat] at h4
    have e : rep [true,false,false] (k+1) ++ false::false::V =
        rep [true,false,false] k ++ (B 3 ++ V) := by
      rw [rep,← rep_snoc,List.append_assoc]
      rfl
    rw [e]
    exact h4
  have h5 := popMany b (k+1) (false::false::V) [true]
  simp only [List.cons_append,rot] at h5
  have h5' : run0 (variant b) (5*(k+1))
      (A (rep [true,false,false] (k+1) ++ false::false::V) [false,true]) =
      some (C (k+1) V) := by
    simp only [C,sect,enc_repeat,endIn,List.append_nil]
    exact h5
  exact pos_then_run (pos_join (pos_join h12 h3') h4') h5'

theorem C_path (b : Bool) (k : Nat) {W : List Bool} {n : Nat} (h : Path n W) :
    ∃ t V, n ≤ t ∧ run0 (variant b) t (C k W) = some (C (k+n) V) := by
  induction h generalizing k with
  | zero W => exact ⟨0,W,by omega,rfl⟩
  | @succ n W V h hp ih =>
    obtain ⟨s,hs,h1⟩ := C_return b k h
    obtain ⟨t,Z,ht,h2⟩ := ih (k+1)
    refine ⟨s+t,Z,by omega,?_⟩
    rw [show k+(n+1)=k+1+n by omega]
    exact join0 h1 h2

def padded : Z0 := ⟨0,zeros 18,[]⟩
def seedWord : List Bool := word "01011000000000000"
def entry (b : Bool) : Nat := if b then 59 else 53

theorem entry_run (b : Bool) :
    run0 (variant b) (entry b) padded = some (C 1 seedWord) := by
  cases b <;> rfl

theorem padded_live (b : Bool) (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 (variant b) t padded = some z := by
  obtain ⟨t,V,ht,h⟩ := C_path b 1 (seed_live n)
  exact ⟨entry b+t,C (1+n) V,by omega,join0 (entry_run b) h⟩

#print axioms padded_live
open BB6.Agent47WeightedHalt BB6.Agent13BlankDelay
open BB6Coverage.Agent50Zipper

def paddedZ : Z := ⟨0,0,zeros 18,[]⟩

theorem padded_embed : embed paddedZ = blank := by
  unfold embed paddedZ blank
  congr 1
  funext x
  simp only [atCell,zeros,List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> simp <;> split <;> rfl

theorem never (b : Bool) (m : Machine) (hm : compatible (variant b) m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr⟩ := padded_live b n
  have hz : (zrun (variant b) t paddedZ).map project = some z :=
    (run_project (variant b) t paddedZ).trans hr
  cases h : zrun (variant b) t paddedZ with
  | none => simp [h] at hz
  | some z' =>
    have H := zrun_sound (variant b) m hm t paddedZ z' h
    rw [padded_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed z') at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover (b : Bool) (B : Nat) : Cover (WeightedBound B) (variant b) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never b m hm)

#print axioms never
#print axioms cover
end BB6.Agent30F03Transport
