import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.LE17038
open BB6Coverage BB6Coverage.Agent31Pump

/-- The exact global Raw56 leaf 17038; F0 is the only undefined slot. -/
def p : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true  => some (some ⟨false,false,3⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true  => some (some ⟨false,true,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true  => some (some ⟨true,true,0⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true  => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,1⟩)
  | 4, true  => some (some ⟨false,false,4⟩)
  | 5, true  => some (some ⟨false,true,4⟩)
  | _, _ => none

/-- Literal certificate-table name for the shared canonical audit emitter. -/
abbrev table : PartialMachine := p

abbrev triple : List Bool := [true,true,true]
abbrev lp : List Bool := [false,true,true,false]
abbrev rp : List Bool := [false,false,false,false,false,false,false]
abbrev lpR : List Bool := [false,true,true]
abbrev tail : List Bool := [true,false,true]

def family (k : Nat) : Z0 :=
  ⟨0,lp ++ rep triple (k+8) ++ [false] ++ rep triple (2*k+4) ++ tail, []⟩

theorem first65 (L : List Bool) :
    run0 p 65 ⟨0,lp ++ triple ++ L,[]⟩ = some ⟨0,lp ++ L,rp ++ triple⟩ := by rfl

theorem transfer65 (L R : List Bool) :
    run0 p 65 ⟨0,lp ++ triple ++ L,rp ++ R⟩ =
      some ⟨0,lp ++ L,rp ++ triple ++ R⟩ := by rfl

theorem transfer7 (L R : List Bool) :
    run0 p 7 ⟨0,lpR ++ L,triple ++ R⟩ =
      some ⟨0,lpR ++ triple ++ L,R⟩ := by rfl

theorem turn40 (L R : List Bool) :
    run0 p 40 ⟨0,lp ++ [false] ++ triple ++ L,rp ++ true :: R⟩ =
      some ⟨0,lpR ++ triple ++ [false] ++ triple ++ triple ++ triple ++ L,R⟩ := by rfl

theorem finish6 (L : List Bool) :
    run0 p 6 ⟨0,lpR ++ L,[true,true]⟩ =
      some ⟨0,lp ++ triple ++ L,[]⟩ := by rfl

theorem rep_triple_succ (n : Nat) : rep triple (n+1) = rep triple n ++ triple := by
  rw [rep_snoc]; rfl

theorem split_triple (n : Nat) :
    rep triple (n+1) = [true] ++ rep triple n ++ [true,true] := by
  have h := rotate true [true,true] n
  change [true] ++ rep triple n = rep triple n ++ [true] at h
  rw [rep_triple_succ]
  calc
    _ = (rep triple n ++ [true]) ++ [true,true] := by simp only [List.append_assoc]; rfl
    _ = _ := by rw [← h]

theorem entry : run0 p 1945 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (k : Nat) :
    run0 p (615+72*k) (family k) = some (family (k+1)) := by
  let L := [false] ++ rep triple (2*k+4) ++ tail
  let L' := rep triple (2*k+3) ++ tail
  have h1 : run0 p 65 (family k) =
      some ⟨0,lp ++ rep triple (k+7) ++ L,rp ++ triple⟩ := by
    simpa only [family,L,rep,List.append_assoc] using first65 (rep triple (k+7) ++ L)
  have h2 := sweepL p 0 lp rp triple triple 65 transfer65 (k+7) L triple
  have h2' : run0 p (65*(k+7)) ⟨0,lp ++ rep triple (k+7) ++ L,rp ++ triple⟩ =
      some ⟨0,lp ++ L,rp ++ rep triple (k+8)⟩ := by
    simpa only [rep_triple_succ,List.append_assoc] using h2
  have h3 : run0 p 40 ⟨0,lp ++ L,rp ++ rep triple (k+8)⟩ =
      some ⟨0,lpR ++ triple ++ [false] ++ rep triple (2*k+6) ++ tail,
        rep triple (k+7) ++ [true,true]⟩ := by
    have h := turn40 L' (rep triple (k+7) ++ [true,true])
    have hL : L = [false] ++ triple ++ L' := by
      dsimp only [L,L']
      rw [show 2*k+4 = (2*k+3)+1 by omega]
      simp only [rep,List.append_assoc]
    have hL' : triple ++ triple ++ triple ++ L' = rep triple (2*k+6) ++ tail := by
      dsimp only [L']
      rw [show 2*k+6 = (2*k+3)+1+1+1 by omega]
      simp only [rep,List.append_assoc]
    have hR : rep triple (k+8) = true :: (rep triple (k+7) ++ [true,true]) := by
      rw [show k+8 = (k+7)+1 by omega,split_triple]
      rfl
    rw [hL,hR]
    simp only [List.append_assoc] at hL' ⊢
    rw [← hL']
    simpa only [List.append_assoc] using h
  have h4 := sweepR p 0 lpR [] triple triple 7
    (by intro a b; simpa only [List.nil_append] using transfer7 a b)
    (k+7) (triple ++ [false] ++ rep triple (2*k+6) ++ tail) [true,true]
  have h4' : run0 p (7*(k+7))
      ⟨0,lpR ++ triple ++ [false] ++ rep triple (2*k+6) ++ tail,
        rep triple (k+7) ++ [true,true]⟩ =
      some ⟨0,lpR ++ rep triple (k+8) ++ [false] ++ rep triple (2*k+6) ++ tail,[true,true]⟩ := by
    simpa only [List.nil_append,List.append_assoc,rep_triple_succ] using h4
  have h5 : run0 p 6 ⟨0,lpR ++ rep triple (k+8) ++ [false] ++ rep triple (2*k+6) ++ tail,[true,true]⟩ =
      some (family (k+1)) := by
    have h := finish6 (rep triple (k+8) ++ [false] ++ rep triple (2*k+6) ++ tail)
    simp only [family,rep,List.append_assoc] at h ⊢
    exact h
  have h := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5
  rw [show 65 + 65*(k+7) + 40 + 7*(k+7) + 6 = 615+72*k by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 1945 (fun k => 615+72*k) entry (by intro k; omega) growth m hm

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent11Raw56.LE17038
