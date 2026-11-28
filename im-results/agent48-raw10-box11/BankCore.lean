import Box11E3B2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Bank
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent48Box11E3B2
open BB6.Agent13BlankDelay (WeightedBound)
def Qb (b : Bool) : List Bool := [b,true]
def Sb (b : Bool) : List Bool := [true,b]
structure Cert (p : PartialMachine) where
  b : Bool
  u : Nat
  r : Nat
  v : Nat
  t : Nat
  l : Nat
  f : Nat
  seed : run0 p 6 ⟨0,[],[]⟩ = some (A 2)
  beginR : ∀ R, run0 p u ⟨0,[],P++R⟩ = some ⟨0,[false]++Qb b,R⟩
  oneR : ∀ L R, run0 p r ⟨0,[false]++L,P++R⟩ = some ⟨0,[false]++Qb b++L,R⟩
  endR : ∀ L, run0 p v ⟨0,[false]++L,[true]⟩ = some ⟨0,[false]++Qb b++L,[]⟩
  turnR : ∀ L, run0 p t ⟨0,[false]++L,[]⟩ = some ⟨2,[true]++L,[true]⟩
  oneL : ∀ L R, run0 p l ⟨2,Sb b++L,R⟩ = some ⟨2,L,P++R⟩
  endL : ∀ R, run0 p f ⟨2,[true],R⟩ = some ⟨0,[],P++P++R⟩
  pos : 0 < u+r+v+t+l+f

def Cert.cost {p} (c : Cert p) (n : Nat) := c.u+c.r*n+c.v+c.t+c.l*(n+2)+c.f

theorem Cert.grow {p} (c : Cert p) (n : Nat) : run0 p (c.cost n) (A (n+1)) = some (A (n+4)) := by
  have h1 : run0 p c.u (A (n+1)) = some ⟨0,[false]++Qb c.b,rep P n++[true]⟩ := by
    simpa only [A,rep,List.append_assoc] using c.beginR (rep P n++[true])
  have h2 := sweepR p 0 [false] [] P (Qb c.b) c.r
    (by simpa only [List.nil_append] using c.oneR) n (Qb c.b) [true]
  have h2' : run0 p (c.r*n) ⟨0,[false]++Qb c.b,rep P n++[true]⟩ =
      some ⟨0,[false]++rep (Qb c.b) (n+1),[true]⟩ := by
    simpa only [List.nil_append,List.append_assoc,rep,rep_snoc] using h2
  have h3 := c.endR (rep (Qb c.b) (n+1))
  have h3' : run0 p c.v ⟨0,[false]++rep (Qb c.b) (n+1),[true]⟩ =
      some ⟨0,[false]++rep (Qb c.b) (n+2),[]⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 := c.turnR (rep (Qb c.b) (n+2))
  have rot : [true] ++ rep (Qb c.b) (n+2) = rep (Sb c.b) (n+2) ++ [true] := by
    exact rotate true [c.b] (n+2)
  rw [rot] at h4
  have h5 := sweepL p 2 [] [] (Sb c.b) P c.l
    (by simpa only [List.nil_append] using c.oneL) (n+2) [true] [true]
  have h5' : run0 p (c.l*(n+2)) ⟨2,rep (Sb c.b) (n+2)++[true],[true]⟩ =
      some ⟨2,[true],rep P (n+2)++[true]⟩ := by simpa only [List.nil_append] using h5
  have h6 := c.endL (rep P (n+2)++[true])
  have H := join0 (join0 (join0 (join0 (join0 h1 h2') h3') h4) h5') h6
  simpa only [Cert.cost,A,rep,List.append_assoc] using H

theorem Cert.never {p} (c : Cert p) (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_growth p (fun k => A (3*k+2)) 6 (fun k => c.cost (3*k+1)) c.seed _ _ m hm
  · intro k
    have h1 : c.r ≤ c.r * (3*k+1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : c.l ≤ c.l * (3*k+1+2) := Nat.le_mul_of_pos_right _ (by omega)
    unfold Cert.cost
    have h := c.pos
    omega
  · intro k
    have H := c.grow (3*k+1)
    simpa only [show 3*k+1+1 = 3*k+2 by omega, show 3*k+1+4 = 3*(k+1)+2 by omega] using H

theorem Cert.weighted {p} (c : Cert p) (B : Nat) (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  intro k d hk hd
  have h := c.never m hm (k+1)
  rw [hk.2] at h
  contradiction
#print axioms Cert.never
#print axioms Cert.weighted

open BB6.Agent49BoxBridge

def refines (p q : PartialMachine) : Bool :=
  slots.all (fun s => match q s with | none => true | some t => decide (p s = some t))
theorem refines_sound {p q : PartialMachine} (h : refines p q = true)
    (m : Machine) (hm : compatible p m) : compatible q m := by
  intro s t ht
  have hs := List.all_eq_true.mp h s (slots_complete s)
  simp only [ht,decide_eq_true_eq] at hs
  exact hm s t hs

def bankCheck (bank : List (Σ p : PartialMachine, Cert p)) (p : PartialMachine) : Bool :=
  bank.any (fun c => refines p c.1)
theorem bankCheck_sound (bank : List (Σ p : PartialMachine, Cert p)) (B : Nat)
    (p : PartialMachine) (h : bankCheck bank p = true) (m : Machine) (hm : compatible p m) :
    DecidedBelow B m := by
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
  exact Or.inl (c.2.never m (refines_sound hc m hm))
#print axioms bankCheck_sound
end BB6.Agent48Bank
