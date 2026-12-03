import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD90
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def O (n : Nat) := rep [true,true] n
def Zeros (n : Nat) := rep [false,false] n
def pack (n : Nat) := Zeros (n+1) ++ [true]
def encL : List Nat → List Bool
  | [] => []
  | n::xs => pack n ++ encL xs
def encR : List Nat → List Bool
  | [] => []
  | n::xs => [false,false] ++ O n ++ true::encR xs

def B (L : List Bool) (xs : List Nat) : Z0 := ⟨1,true::L,true::encR xs⟩
def C (n : Nat) (xs : List Nat) (L : List Bool) : Z0 :=
  ⟨2,true::true::L,O n ++ true::encR xs⟩
def A (xs : List Nat) : Z0 := ⟨0,[],false::true::true::encR xs⟩

def Live (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t a = some b
def Reach (a b : Z0) : Prop := ∃ t, run0 table t a = some b
theorem compose {a b c} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨s,hs,g⟩ := g
  exact ⟨t+s,by omega,join0 h g⟩
theorem composeR {a b c} (h : Live a b) (g : Reach b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨s,g⟩ := g
  exact ⟨t+s,by omega,join0 h g⟩
theorem forget {a b} (h : Live a b) : Reach a b := by
  obtain ⟨t,_,h⟩ := h
  exact ⟨t,h⟩

theorem encL_append (xs ys : List Nat) :
    encL (xs ++ ys) = encL xs ++ encL ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,encL,ih,List.append_assoc]

theorem pairSweep (m : Nat) (L R : List Bool) :
    run0 table (2*m) ⟨2,true::L,O m ++ R⟩ =
      some ⟨2,true::(Zeros m ++ L),R⟩ := by
  simpa only [O,Zeros,List.nil_append,List.cons_append] using
    sweepR table 2 [true] [] [true,true] [false,false] 2
      (by intro L R; rfl) m L R

theorem scan (xs : List Nat) (m : Nat) (L : List Bool) :
    Live (C m xs L) (B ([false,true] ++ encL xs.reverse ++ pack m ++ L) []) := by
  induction xs generalizing m L with
  | nil =>
    have h := pairSweep m (true::L) [true]
    have g : run0 table 8 ⟨2,true::(Zeros m ++ true::L),[true]⟩ =
        some (B ([false,true] ++ pack m ++ L) []) := by
      simp only [B,pack,Zeros,rep,List.append_assoc,List.cons_append,List.nil_append]
      rfl
    have H := join0 h g
    exact ⟨2*m+8,by omega,by simpa only [C,encR,encL,List.reverse_nil,List.append_nil,List.nil_append] using H⟩
  | cons x xs ih =>
    have h := pairSweep m (true::L) (true::encR (x::xs))
    have g : run0 table 5 ⟨2,true::(Zeros m ++ true::L),true::encR (x::xs)⟩ =
        some (C x xs (pack m ++ L)) := by
      cases x <;> simp only [C,pack,Zeros,O,encR,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
    have H : Live (C m (x::xs) L) (C x xs (pack m ++ L)) :=
      ⟨2*m+5,by omega,join0 h g⟩
    have HH := compose H (ih x (pack m ++ L))
    simpa only [List.reverse_cons,encL_append,encL,List.append_nil,List.append_assoc] using HH

theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table (22*n) ⟨1,false::false::(Zeros n ++ L),true::false::false::R⟩ =
      some ⟨1,false::false::L,true::false::false::(O n ++ R)⟩ := by
  simpa only [Zeros,O,List.cons_append,List.nil_append] using
    sweepL table 1 [false,false] [true,false,false] [false,false] [true,true] 22
      (by intro L R; rfl) n L R

theorem pop (n : Nat) (L : List Bool) (xs : List Nat) :
    Live (B ([false,true] ++ Zeros n ++ true::L) xs) (B L (n::xs)) := by
  cases n with
  | zero => exact ⟨7,by omega,rfl⟩
  | succ n =>
    have h : run0 table 7 (B ([false,true] ++ Zeros (n+1) ++ true::L) xs) =
        some ⟨1,false::false::(Zeros n ++ true::L),true::false::false::true::encR xs⟩ := by rfl
    have g := leftSweep n (true::L) (true::encR xs)
    have k : run0 table 22 ⟨1,[false,false] ++ true::L,true::false::false::(O n ++ true::encR xs)⟩ =
        some (B L ((n+1)::xs)) := by rfl
    exact ⟨7+22*n+22,by omega,join0 (join0 h g) k⟩

theorem fill (b : Nat)
    (D : ∀ a L xs, 0 < List.length xs → List.length xs < b →
      ∃ ys, ys.length = xs.length+1 ∧ Live (B (pack a ++ L) xs) (B L ys))
    (ps xs : List Nat) (L : List Bool) (hx : 0 < xs.length)
    (hb : xs.length + ps.length ≤ b) :
    ∃ ys, ys.length = xs.length+ps.length ∧ Reach (B (encL ps ++ L) xs) (B L ys) := by
  induction ps generalizing xs with
  | nil => exact ⟨xs,by simp,⟨0,rfl⟩⟩
  | cons a ps ih =>
    have hlt : xs.length < b := by simp only [List.length_cons] at hb; omega
    obtain ⟨zs,hz,h⟩ := D a (encL ps ++ L) xs hx hlt
    obtain ⟨ys,hy,g⟩ := ih zs (by omega) (by simp only [List.length_cons] at hb; omega)
    exact ⟨ys,by simp only [List.length_cons]; omega,
      forget (composeR (by simpa only [encL,List.append_assoc] using h) g)⟩

theorem rebuild (b : Nat)
    (D : ∀ a L xs, 0 < List.length xs → List.length xs < b →
      ∃ ys, ys.length = xs.length+1 ∧ Live (B (pack a ++ L) xs) (B L ys))
    (ps : List Nat) (L : List Bool) (hp : 0 < ps.length) (hb : ps.length ≤ b) :
    ∃ ys, ys.length = ps.length ∧ Live (B ([false,true] ++ encL ps ++ L) []) (B L ys) := by
  cases ps with
  | nil => simp at hp
  | cons a ps =>
    have h := pop (a+1) (encL ps ++ L) []
    have h' : Live (B ([false,true] ++ encL (a::ps) ++ L) [])
        (B (encL ps ++ L) [a+1]) := by
      simpa only [encL,pack,List.append_assoc,List.cons_append,List.nil_append] using h
    obtain ⟨ys,hy,g⟩ := fill b D ps [a+1] L (by simp)
      (by simp only [List.length_cons,List.length_nil] at hb ⊢; omega)
    exact ⟨ys,by simp only [List.length_cons,List.length_nil] at hy ⊢; omega,composeR h' g⟩

theorem drainThrough (b : Nat) : ∀ a L xs, 0 < List.length xs → List.length xs ≤ b →
    ∃ ys, ys.length = xs.length+1 ∧ Live (B (pack a ++ L) xs) (B L ys) := by
  induction b with
  | zero => intro a L xs hx hb; omega
  | succ b ih =>
    intro a L xs hx hb
    cases xs with
    | nil => simp at hx
    | cons p qs =>
      let T := [false,true] ++ Zeros a ++ true::L
      have h : run0 table 15 (B (pack a ++ L) (p::qs)) = some (C (p+1) qs T) := by
        cases p <;> simp only [B,C,T,pack,Zeros,O,encR,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
      have h' : Live (B (pack a ++ L) (p::qs)) (C (p+1) qs T) := ⟨15,by omega,h⟩
      have g := scan qs (p+1) T
      let ps := qs.reverse ++ [p+1]
      have hlen : ps.length = (p::qs).length := by simp [ps]
      have g' : Live (C (p+1) qs T) (B ([false,true] ++ encL ps ++ T) []) := by
        simpa only [ps,encL_append,encL,List.append_nil,List.append_assoc] using g
      obtain ⟨ys,hy,k⟩ := rebuild (b+1)
        (fun a L xs hx hlt => ih a L xs hx (by omega)) ps T
        (by omega) (by omega)
      have e : Live (B T ys) (B L (a::ys)) := pop a L ys
      exact ⟨a::ys,by simp only [List.length_cons] at *; omega,
        compose (compose (compose h' g') k) e⟩

theorem grow (xs : List Nat) :
    ∃ ys, ys.length = xs.length+1 ∧ Live (A xs) (A ys) := by
  have h : Live (A xs) (C 0 xs [true]) := ⟨2,by omega,rfl⟩
  let ps := xs.reverse ++ [0]
  have hlen : ps.length = xs.length+1 := by simp [ps]
  have g : Live (C 0 xs [true]) (B ([false,true] ++ encL ps ++ [true]) []) := by
    simpa only [ps,encL_append,encL,List.append_nil,List.append_assoc] using scan xs 0 [true]
  obtain ⟨ys,hy,k⟩ := rebuild (xs.length+1)
    (fun a L zs hz hlt => drainThrough xs.length a L zs hz (by omega))
    ps [true] (by omega) (by omega)
  have e : Live (B [true] ys) (A ys) := ⟨2,by omega,rfl⟩
  exact ⟨ys,by omega,compose (compose (compose h g) k) e⟩

theorem seed : run0 table 17 ⟨0,[],[]⟩ = some (A [0]) := rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t xs, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (A xs) := by
    intro k
    induction k with
    | zero => exact ⟨17,[0],by omega,seed⟩
    | succ k ih =>
      obtain ⟨t,xs,ht,hr⟩ := ih
      obtain ⟨ys,_,s,hs,h⟩ := grow xs
      exact ⟨t+s,ys,by omega,join0 hr h⟩
  intro n
  obtain ⟨t,xs,ht,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (A xs) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent32Raw30ZeroREOneRD90
