import SweepPumping
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF1RE.M380
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none

abbrev z := false
abbrev o := true
abbrev P : List Bool := [o,z]
abbrev A (L R : List Bool) : Z0 := ⟨0,L,R⟩
abbrev B (L R : List Bool) : Z0 := ⟨1,L,R⟩
abbrev ones (y : Nat) := rep [o] y
abbrev zeros (y : Nat) := rep [z] y
def word (k y : Nat) : List Bool := rep P k ++ ones y

def Live (a b : Z0) : Prop := ∃ k, 0 < k ∧ run0 table k a = some b
theorem joinLive {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem enterF (T R : List Bool) : Live (A (z::T) (o::z::R)) (B (z::z::o::T) R) :=
  ⟨2,by decide,rfl⟩
theorem enterG (T R : List Bool) : Live (A (z::T) (o::o::z::R)) (B (z::z::z::o::T) R) :=
  ⟨3,by decide,rfl⟩
theorem enterOuter (R : List Bool) : Live (A [] (o::z::R)) (B [z,z,o] R) :=
  ⟨2,by decide,rfl⟩
theorem push (T R : List Bool) :
    Live (B (z::z::T) (o::z::o::z::R)) (A (z::z::z::o::z::T) (o::R)) :=
  ⟨5,by decide,rfl⟩
theorem pop3 (T R : List Bool) :
    Live (A (o::o::z::z::o::z::T) R) (A T (o::z::o::z::o::z::R)) :=
  ⟨8,by decide,rfl⟩
theorem pop1 (T R : List Bool) :
    Live (A (o::z::T) R) (A T (o::z::R)) :=
  ⟨2,by decide,rfl⟩
theorem pop1b (T R : List Bool) :
    Live (A (o::o::z::T) R) (A (o::T) (o::z::R)) :=
  ⟨4,by decide,rfl⟩
theorem popOuter (R : List Bool) : Live (A [o] R) (A [] (o::z::R)) :=
  ⟨2,by decide,rfl⟩
theorem popOuter2 (R : List Bool) : Live (A [o,o] R) (A [o] (o::z::R)) :=
  ⟨4,by decide,rfl⟩

theorem core1base (y : Nat) (T : List Bool) :
    Live (B (z::z::T) (ones (y+1))) (A T (word 1 (y+3))) := by
  have h1 : run0 table 1 (B (z::z::T) (ones (y+1))) =
      some ⟨2,o::o::z::T,ones y⟩ := by rfl
  have h2 := sweepR table 2 [o] [] [o] [z] 1 (by intro L R; rfl) y (o::z::T) []
  simp only [List.append_nil,List.nil_append] at h2
  have h3 : run0 table 2 ⟨2,[o]++zeros y++o::z::T,[]⟩ =
      some ⟨3,zeros (y+3)++o::z::T,[]⟩ := by rfl
  have h4 := sweepL table 3 [] [] [z] [o] 1 (by intro L R; rfl) (y+3) (o::z::T) []
  simp only [List.append_nil,List.nil_append] at h4
  have h5 : run0 table 6 ⟨3,o::z::T,ones (y+3)⟩ =
      some (A T (word 1 (y+3))) := by
    rfl
  exact ⟨1+1*y+2+1*(y+3)+6,by omega,join0 (join0 (join0 (join0 h1 h2) h3) h4) h5⟩

def delta : Nat → Nat
  | 0 => 2
  | n+1 => delta n + delta n

theorem delta_pos (n : Nat) : 0 < delta n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [delta]; omega

theorem core1 (n y : Nat) (hy : 0 < y) (T : List Bool) :
    Live (B (z::z::T) (word (3*n) y)) (A T (word (3*n+1) (y+delta n))) := by
  induction n generalizing y T with
  | zero =>
    cases y with
    | zero => omega
    | succ y => exact core1base y T
  | succ n ih =>
    let M := z::z::o::z::T
    have h1 := push T (word (3*n+1) y)
    have h2 := joinLive (enterG M (word (3*n) y)) (ih y hy (z::o::M))
    have h3 := joinLive (enterF (o::M) (word (3*n) (y+delta n)))
      (ih (y+delta n) (by omega) (o::o::M))
    have h4 := pop3 T (word (3*n+1) (y+delta n+delta n))
    have H := joinLive (joinLive (joinLive h1 h2) h3) h4
    rw [show 3*(n+1)=3*n+3 by omega]
    simpa only [delta,← Nat.add_assoc,word,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem core2base (y : Nat) (T : List Bool) :
    Live (B (z::z::T) (word 1 (y+2))) (A (o::T) (word 2 (y+3))) := by
  have h1 : Live (B (z::z::T) (word 1 (y+2)))
      (A (z::o::z::T) (word 1 (y+1))) := ⟨9,by decide,rfl⟩
  have h2 := enterF (o::z::T) (word 0 (y+1))
  have h3 := core1 0 (y+1) (by omega) (o::o::z::T)
  have h4 := pop1b T (word 1 (y+3))
  exact joinLive (joinLive (joinLive h1 h2) h3) h4

def extra : Nat → Nat
  | 0 => 1
  | n+1 => extra n + delta (n+1)

theorem extra_pos (n : Nat) : 0 < extra n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [extra]; omega

theorem core2 (n y : Nat) (hy : 2 ≤ y) (T : List Bool) :
    Live (B (z::z::T) (word (3*n+1) y)) (A (o::T) (word (3*n+2) (y+extra n))) := by
  induction n generalizing y T with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ k, y=k+2 := ⟨y-2,by omega⟩
    exact core2base k T
  | succ n ih =>
    let M := z::z::o::z::T
    have h1 := push T (word (3*n+2) y)
    have h2 := joinLive (enterG M (word (3*n+1) y)) (ih y hy (z::o::M))
    have h3 := pop1 (o::M) (word (3*n+2) (y+extra n))
    have h4 := pop1 (z::o::z::T) (word (3*n+3) (y+extra n))
    have h5 := enterF (o::z::T) (word (3*n+3) (y+extra n))
    have h6 := core1 (n+1) (y+extra n) (by omega) (o::o::z::T)
    rw [show 3*(n+1)=3*n+3 by omega] at h6
    have h7 := pop1b T (word (3*n+4) (y+extra n+delta (n+1)))
    have H := joinLive (joinLive (joinLive (joinLive (joinLive (joinLive h1 h2) h3) h4) h5) h6) h7
    rw [show 3*(n+1)+1=3*n+4 by omega,show 3*(n+1)+2=3*n+5 by omega]
    simpa only [extra,← Nat.add_assoc,word,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem outer1 (n y : Nat) (hy : 0 < y) :
    Live (A [] (word (3*n+1) y)) (A [] (word (3*n+2) (y+delta n))) :=
  joinLive (joinLive (enterOuter (word (3*n) y)) (core1 n y hy [o]))
    (popOuter (word (3*n+1) (y+delta n)))

theorem outer2 (n y : Nat) (hy : 2 ≤ y) :
    Live (A [] (word (3*n+2) y)) (A [] (word (3*n+4) (y+extra n))) :=
  joinLive (joinLive (joinLive (enterOuter (word (3*n+1) y)) (core2 n y hy [o]))
    (popOuter2 (word (3*n+2) (y+extra n))))
    (popOuter (word (3*n+3) (y+extra n)))

def mass : Nat → Nat
  | 0 => 2
  | n+1 => mass n + extra n + delta (n+1)

theorem mass_ge (n : Nat) : 2 ≤ mass n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [mass]; omega

def frame (n : Nat) : Z0 := A [] (word (3*n+2) (mass n))

theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl

theorem advance (n : Nat) : Live (frame n) (frame (n+1)) := by
  have h1 := outer2 n (mass n) (mass_ge n)
  have h2 := outer1 (n+1) (mass n+extra n) (by have h := mass_ge n; omega)
  rw [show 3*(n+1)+1=3*n+4 by omega] at h2
  exact joinLive h1 h2

noncomputable def cost (n : Nat) := Classical.choose (advance n)
theorem positive (n : Nat) : 0 < cost n := (Classical.choose_spec (advance n)).1
theorem growth (n : Nat) : run0 table (cost n) (frame n) = some (frame (n+1)) :=
  (Classical.choose_spec (advance n)).2
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 cost first positive growth m hm

#print axioms core1
#print axioms core2
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RE.M380
