import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RB.Triple
open BB6Coverage BB6Coverage.Agent31Pump

def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,if v then 3 else 2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | _,_ => none

def Reach (v : Bool) (a b : Z0) : Prop := ∃ t, run0 (table v) t a = some b
theorem reach (v : Bool) {a b : Z0} {t : Nat} (h : run0 (table v) t a = some b) : Reach v a b := ⟨t,h⟩
theorem trans (v : Bool) {a b c : Z0} (h : Reach v a b) (g : Reach v b c) : Reach v a c := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨t+u,join0 ht hu⟩

abbrev w010 : List Bool := [false,true,false]
abbrev w011 : List Bool := [false,true,true]
abbrev w001 : List Bool := [false,false,true]
abbrev w000 : List Bool := [false,false,false]
def input (n : Nat) : List Bool := rep w010 n ++ [false,false]
def right (n : Nat) : List Bool := true::false::input n
def F (L : List Bool) (n : Nat) : Z0 := ⟨5,L,right n⟩
def B (b : Bool) (L : List Bool) (R : List Bool) : Z0 := ⟨1,false::b::L,R⟩

theorem loadOne (v b : Bool) (L R : List Bool) : run0 (table v) 5
    (B b L (w010++R)) = some (B true ([false,true,b]++L) R) := by cases v <;> cases b <;> rfl

theorem loadEnd (v : Bool) (L : List Bool) : run0 (table v) 10
    (B true L (input 0)) = some (F L 0) := by cases v <;> rfl

theorem load (v : Bool) (n : Nat) (L : List Bool) : Reach v (B true L (input n)) (F (rep w011 n++L) 0) := by
  induction n generalizing L with
  | zero => exact reach v (loadEnd v L)
  | succ n ih =>
    have h := trans v (reach v (loadOne v true L (input n))) (ih (w011++L))
    have e : rep w011 n ++ (w011 ++ L) = rep w011 (n+1) ++ L := by rw [← List.append_assoc, rep_snoc]; rfl
    rw [e] at h
    simpa only [input,rep,List.append_assoc] using h

theorem pop (v : Bool) (L : List Bool) (n : Nat) : Reach v (F (w001++L) n) (F L (n+1)) := by
  apply reach v (t:=3)
  cases v <;> rfl

theorem setup (v : Bool) (L : List Bool) (n : Nat) : run0 (table v) 3
    (F (w000++L) n) = some (B true L (input (n+1))) := by cases v <;> rfl

theorem setupEmpty (v : Bool) (n : Nat) : run0 (table v) 3
    (F [] n) = some (B true [] (input (n+1))) := by cases v <;> rfl

theorem initialTurn (v b : Bool) (L R : List Bool) : run0 (table v) (if v then 6 else 8)
    ⟨5,false::true::b::L,true::false::R⟩ = some (B false (false::false::b::L) R) := by cases v <;> cases b <;> rfl

theorem turnEnd (v : Bool) (L : List Bool) : run0 (table v) 10
    (B false L (input 0)) = some (B true L (input 0)) := by cases v <;> rfl

def T (v : Bool) (n : Nat) : Prop := ∀ b L, Reach v (F (false::true::b::L) n) (F (false::false::b::L) n)
def Z (v : Bool) (n : Nat) : Prop := ∀ L, Reach v (F (w000++L) n) (F (w011++L) n)

theorem drain (v : Bool) (n : Nat) (ht : ∀ j, j < n → T v j) (L : List Bool) :
    Reach v (F (rep w011 n++L) 0) (F L n) := by
  induction n generalizing L with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have h := ih (fun j hj => ht j (by omega)) (w011++L)
    have g := trans v h (trans v (ht n (by omega) true L) (pop v L n))
    simpa only [rep,List.append_assoc,← rep_snoc] using g

theorem all (v : Bool) (n : Nat) : T v n ∧ Z v n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ht : ∀ j, j<n → T v j := fun j hj => (ih j hj).1
    have hz : Z v n := by
      intro L
      have h := trans v (reach v (setup v L n)) (load v (n+1) L)
      have g := drain v n ht (w011++L)
      have h' : Reach v (F (w000++L) n) (F (rep w011 n ++ (w011++L)) 0) := by
        simpa only [rep,List.append_assoc,← rep_snoc] using h
      exact trans v h' g
    refine ⟨?_,hz⟩
    intro b L
    have h := reach v (initialTurn v b L (input n))
    cases n with
    | zero =>
      exact trans v h (trans v (reach v (turnEnd v (false::false::b::L))) (reach v (loadEnd v (false::false::b::L))))
    | succ n =>
      let M := false::false::b::L
      have h1 : Reach v (F (false::true::b::L) (n+1)) (B true (w010++M) (input n)) :=
        trans v h (reach v (loadOne v false M (input n)))
      have h2 := trans v h1 (load v n (w010++M))
      have h3 := trans v h2 (drain v n (fun j hj => ht j (by omega)) (w010++M))
      have h4 := trans v h3 ((ih n (by omega)).1 false M)
      have h5 := trans v h4 ((ih n (by omega)).2 M)
      have h6 := trans v h5 ((ih n (by omega)).1 true M)
      exact trans v h6 (pop v M n)

def family (n : Nat) : Z0 := F [] n

theorem entry (v : Bool) : run0 (table v) 11 ⟨0,[],[]⟩ = some (family 0) := by cases v <;> rfl

theorem remainder (v : Bool) (n : Nat) : Reach v (B true [] (input (n+1))) (family (n+1)) :=
  trans v (load v (n+1) []) (drain v (n+1) (fun j _ => (all v j).1) [])

noncomputable def cost (v : Bool) (n : Nat) : Nat := 3 + Classical.choose (remainder v n)

theorem growth (v : Bool) (n : Nat) : run0 (table v) (cost v n) (family n) = some (family (n+1)) :=
  join0 (setupEmpty v n) (Classical.choose_spec (remainder v n))
theorem positive (v : Bool) (n : Nat) : 0 < cost v n := by unfold cost; omega

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 11 (cost v) (entry v) (positive v) (growth v) m hm

#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RB.Triple
