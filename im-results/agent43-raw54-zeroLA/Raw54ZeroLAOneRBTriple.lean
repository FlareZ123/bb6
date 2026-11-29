import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace BB6.Agent43Raw54OneRBTriple
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- 1RB1LF_1RC0LD_0RD0RC_1LD0LE_1RB0LA_---1RB, F0 hole. -/
def p : PartialMachine := FAR.fromCodes [7,22,11,12,13,9,14,16,7,0,24,7]
abbrev F : List Bool := [false]
abbrev T : List Bool := [true]
abbrev FF : List Bool := [false,false]
abbrev TT : List Bool := [true,true]
abbrev FFF : List Bool := [false,false,false]
abbrev TTT : List Bool := [true,true,true]
abbrev zs (n : Nat) := rep F n
abbrev os (n : Nat) := rep T n
abbrev C (L : List Bool) (b : Nat) (R : List Bool) : Z0 := ⟨0,F++L,FF++os b++R⟩
abbrev E (L : List Bool) (z : Nat) (R : List Bool) : Z0 := ⟨0,T++L,zs z++R⟩
abbrev G (L : List Bool) (z : Nat) (R : List Bool) : Z0 := C L 2 (zs z++R)
def Reaches (a b : Z0) : Prop := ∃ n, run0 p n a = some b
theorem reach_trans {a b c : Z0} (h : Reaches a b) (g : Reaches b c) : Reaches a c := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,join0 h g⟩
theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]
theorem scan_right (L R : List Bool) : run0 p 1 ⟨2,T++L,T++R⟩ = some ⟨2,T++F++L,R⟩ := by rfl
theorem scan_left (L R : List Bool) : run0 p 1 ⟨3,F++L,R⟩ = some ⟨3,L,T++R⟩ := by rfl
theorem first_scan (L R : List Bool) (b : Nat) :
    run0 p (8+b) (C L (b+2) (F++R)) = some ⟨3,R.headD false::(zs (b+2)++os 4++L),R.tail⟩ := by
  have h₀ : run0 p 6 (C L (b+2) (F++R)) = some ⟨2,T++os 4++L,os b++F++R⟩ := by
    simp only [C,os,rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h₁ : run0 p b ⟨2,T++os 4++L,os b++F++R⟩ = some ⟨2,T++zs b++os 4++L,F++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using
      sweepR p 2 T [] T F 1 scan_right b (os 4++L) (F++R)
  have h₂ : run0 p 2 ⟨2,T++zs b++os 4++L,F++R⟩ = some ⟨3,R.headD false::(zs (b+2)++os 4++L),R.tail⟩ := by
    simp only [zs,os,rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  simpa only [show 6+b+2=8+b by omega] using join0 (join0 h₀ h₁) h₂
theorem separated (L R : List Bool) (b : Nat) : Reaches (C L (b+2) (FF++R)) (E (T++L) 2 (os (b+3)++R)) := by
  have h₀ := first_scan L (F++R) b
  have h₀' : run0 p (8+b) (C L (b+2) (FF++R)) = some ⟨3,zs (b+3)++os 4++L,R⟩ := by
    simpa only [show b+3=(b+2)+1 by omega,rep,List.append_assoc,List.cons_append,List.nil_append,List.headD_cons,List.tail_cons] using h₀
  have h₁ : run0 p (b+3) ⟨3,zs (b+3)++os 4++L,R⟩ = some ⟨3,os 4++L,os (b+3)++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepL p 3 [] [] F T 1 scan_left (b+3) (os 4++L) R
  have h₂ : run0 p 2 ⟨3,os 4++L,os (b+3)++R⟩ = some (E (T++L) 2 (os (b+3)++R)) := by rfl
  exact ⟨_,join0 (join0 h₀' h₁) h₂⟩
theorem merged (L R : List Bool) (b c : Nat) :
    Reaches (C L (b+2) (F++os (c+2)++FF++R)) (C (zs b++os 4++L) (c+3) R) := by
  have h₀ := first_scan L (os (c+2)++FF++R) b
  have h₀' : run0 p (8+b) (C L (b+2) (F++os (c+2)++FF++R)) = some ⟨3,T++zs (b+2)++os 4++L,os (c+1)++FF++R⟩ := by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.headD_cons,List.tail_cons] using h₀
  have h₁ : run0 p 3 ⟨3,T++zs (b+2)++os 4++L,os (c+1)++FF++R⟩ = some ⟨2,T++TT++zs (b+1)++os 4++L,os c++FF++R⟩ := by
    simp only [zs,os,rep,List.append_assoc,List.cons_append,List.nil_append]; rfl
  have h₂ : run0 p c ⟨2,T++TT++zs (b+1)++os 4++L,os c++FF++R⟩ = some ⟨2,T++zs c++TT++zs (b+1)++os 4++L,FF++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepR p 2 T [] T F 1 scan_right c (TT++zs (b+1)++os 4++L) (FF++R)
  have h₃ : run0 p 2 ⟨2,T++zs c++TT++zs (b+1)++os 4++L,FF++R⟩ = some ⟨3,zs (c+3)++TT++zs (b+1)++os 4++L,R⟩ := by
    simp only [zs,os,rep,List.append_assoc,List.cons_append,List.nil_append]; rfl
  have h₄ : run0 p (c+3) ⟨3,zs (c+3)++TT++zs (b+1)++os 4++L,R⟩ = some ⟨3,TT++zs (b+1)++os 4++L,os (c+3)++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepL p 3 [] [] F T 1 scan_left (c+3) (TT++zs (b+1)++os 4++L) R
  have h₅ : run0 p 2 ⟨3,TT++zs (b+1)++os 4++L,os (c+3)++R⟩ = some (C (zs b++os 4++L) (c+3) R) := by rfl
  exact ⟨_,join0 (join0 (join0 (join0 (join0 h₀' h₁) h₂) h₃) h₄) h₅⟩

theorem rep_mul (P : List Bool) (a k : Nat) : rep (rep P a) k = rep P (a*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,rep_add,rep,ih,rep_add] <;> simp [rep]
theorem triple (L R : List Bool) : run0 p 5 ⟨0,TTT++L,R⟩ = some ⟨0,L,FFF++R⟩ := by rfl
theorem finish_one (L R : List Bool) : run0 p 11 (E (T++FF++L) 2 R) = some (G L 1 R) := by rfl
theorem finish_two (L R : List Bool) : run0 p 12 (E (TT++FF++L) 2 R) = some (G L 2 R) := by rfl
theorem canonical (L R : List Bool) (n : Nat) (hn : n%3 ≠ 0) :
    Reaches (E (os n++FF++L) 2 R) (G L n R) := by
  let k := n/3
  have h : n = 3*k+1 ∨ n = 3*k+2 := by dsimp [k]; omega
  have ht : rep TTT k = os (3*k) := rep_mul T 3 k
  have hf : rep FFF k = zs (3*k) := rep_mul F 3 k
  have H : zs (3*k)++FF = FF++zs (3*k) := by
    change rep F (3*k) ++ rep F 2 = rep F 2 ++ rep F (3*k)
    rw [← rep_add,← rep_add,Nat.add_comm]
  have H' := congrArg (· ++ R) H
  simp only [List.append_assoc] at H'
  rcases h with h|h
  · have hs := sweepL p 0 [] [] TTT FFF 5 triple k (TT++FF++L) (FF++R)
    rw [ht,hf] at hs
    have hs' : run0 p (5*k) (E (os n++FF++L) 2 R) = some (E (T++FF++L) 2 (zs (3*k)++R)) := by
      have e : T++(os n++FF++L) = os (3*k)++(TT++FF++L) := by
        rw [h]
        simp only [List.append_assoc]
        change rep T 1 ++ (rep T _ ++ (FF++L)) = _
        rw [← List.append_assoc,← rep_add,show 1+(3*k+1)=3*k+2 by omega,rep_add,List.append_assoc]; rfl
      unfold E; rw [e]
      change run0 p (5*k) ⟨0,os (3*k)++(TT++FF++L),FF++R⟩ = some ⟨0,TT++FF++L,FF++(zs (3*k)++R)⟩
      simpa only [List.nil_append,List.append_assoc,H'] using hs
    have J := join0 hs' (finish_one L (zs (3*k)++R))
    have he : G L 1 (zs (3*k)++R) = G L n R := by
      rw [h,show 3*k+1=1+3*k by omega]
      simp only [G,C,zs,rep_add,List.append_assoc]
    exact ⟨_,J.trans (congrArg some he)⟩
  · have hs := sweepL p 0 [] [] TTT FFF 5 triple k (TTT++FF++L) (FF++R)
    rw [ht,hf] at hs
    have hs' : run0 p (5*k) (E (os n++FF++L) 2 R) = some (E (TT++FF++L) 2 (zs (3*k)++R)) := by
      have e : T++(os n++FF++L) = os (3*k)++(TTT++FF++L) := by
        rw [h]
        simp only [List.append_assoc]
        change rep T 1 ++ (rep T _ ++ (FF++L)) = _
        rw [← List.append_assoc,← rep_add,show 1+(3*k+2)=3*k+3 by omega,rep_add,List.append_assoc]; rfl
      unfold E; rw [e]
      change run0 p (5*k) ⟨0,os (3*k)++(TTT++FF++L),FF++R⟩ = some ⟨0,TTT++FF++L,FF++(zs (3*k)++R)⟩
      simpa only [List.nil_append,List.append_assoc,H'] using hs
    have J := join0 hs' (finish_two L (zs (3*k)++R))
    have he : G L 2 (zs (3*k)++R) = G L n R := by
      rw [h,show 3*k+2=2+3*k by omega]
      simp only [G,C,zs,rep_add,List.append_assoc]
    exact ⟨_,J.trans (congrArg some he)⟩
theorem rep_app (P : List Bool) (a b : Nat) (L : List Bool) : rep P a ++ (rep P b ++ L) = rep P (a+b) ++ L := by rw [rep_add,List.append_assoc]
def size : Nat → Nat | 0 => 0 | k+1 => 2*size k+2
theorem size_mod (k : Nat) : (2*size k+1)%3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [size]; omega
def Insert (m : Nat) : Prop := ∀ L R, Reaches (G (zs (m+2)++L) (2*m+2) R) (G L (2*m+1) (os (m+3)++R))
def Merge (m : Nat) : Prop := ∀ L R c, Reaches (G (zs m++L) (2*m+1) (os (c+2)++FF++R)) (C (zs m++os (2*m+4)++L) (c+3) R)
def Process (m : Nat) : Prop := ∀ L R b, Reaches (C (zs m++L) (b+2) (zs (2*m)++R)) (C (os (2*m)++L) (b+m+2) R)
theorem ff_app (n : Nat) (R : List Bool) : FF ++ (zs n ++ R) = zs (2+n) ++ R := rep_app F 2 n R
theorem t_app (n : Nat) (R : List Bool) : T ++ (os n ++ R) = os (1+n) ++ R := rep_app T 1 n R
theorem zs_ff (n : Nat) (R : List Bool) : zs n ++ (FF ++ R) = zs (n+2) ++ R := rep_app F n 2 R
theorem zs_f (n : Nat) (R : List Bool) : zs n ++ (F ++ R) = zs (n+1) ++ R := rep_app F n 1 R
theorem f_app (n : Nat) (R : List Bool) : F ++ (zs n ++ R) = zs (1+n) ++ R := rep_app F 1 n R
macro "wordsolve" : tactic => `(tactic| (simp only [G,C,E,zs,os,List.append_assoc,rep_app,ff_app,t_app,zs_ff,zs_f,f_app]; iterate 8 (all_goals first | rfl | omega | congr 1)))
macro "fromreach" h:term : tactic => `(tactic| (refine Eq.mp ?_ $h; congr 1 <;> wordsolve))
theorem recursive_step (m : Nat) (hm : (2*m+1)%3 ≠ 0) (hi : Insert m) (hh : Merge m) (hp : Process m) :
    Insert (2*m+2) ∧ Merge (2*m+2) ∧ Process (2*m+2) := by
  have hm' : (4*m+5)%3 ≠ 0 := by omega
  refine ⟨?_,?_,?_⟩
  · intro L R
    have h1 : Reaches (G (zs (2*m+4)++L) (4*m+6) R)
        (G (zs (m+2)++L) (2*m+1) (os (m+3)++zs (2*m+4)++R)) := by
      fromreach hi (zs (m+2)++L) (zs (2*m+4)++R)
    have h2 : Reaches (G (zs (m+2)++L) (2*m+1) (os (m+3)++zs (2*m+4)++R))
        (C (zs m++os (2*m+4)++FF++L) (m+4) (zs (2*m+2)++R)) := by
      fromreach hh (FF++L) (zs (2*m+2)++R) (m+1)
    have h3 : Reaches (C (zs m++os (2*m+4)++FF++L) (m+4) (zs (2*m+2)++R))
        (C (os (4*m+4)++FF++L) (2*m+4) (FF++R)) := by
      fromreach hp (os (2*m+4)++FF++L) (FF++R) (m+2)
    have h4 : Reaches (C (os (4*m+4)++FF++L) (2*m+4) (FF++R))
        (E (os (4*m+5)++FF++L) 2 (os (2*m+5)++R)) := by
      fromreach separated (os (4*m+4)++FF++L) R (2*m+2)
    have h5 := canonical L (os (2*m+5)++R) (4*m+5) hm'
    fromreach reach_trans (reach_trans (reach_trans (reach_trans h1 h2) h3) h4) h5
  · intro L R c
    have h1 : Reaches (G (zs (2*m+2)++L) (4*m+5) (os (c+2)++FF++R))
        (G (zs m++L) (2*m+1) (os (m+3)++zs (2*m+3)++os (c+2)++FF++R)) := by
      fromreach hi (zs m++L) (zs (2*m+3)++os (c+2)++FF++R)
    have h2 : Reaches (G (zs m++L) (2*m+1) (os (m+3)++zs (2*m+3)++os (c+2)++FF++R))
        (C (zs m++os (2*m+4)++L) (m+4) (zs (2*m+1)++os (c+2)++FF++R)) := by
      fromreach hh L (zs (2*m+1)++os (c+2)++FF++R) (m+1)
    have h3 : Reaches (C (zs m++os (2*m+4)++L) (m+4) (zs (2*m+1)++os (c+2)++FF++R))
        (C (os (4*m+4)++L) (2*m+4) (F++os (c+2)++FF++R)) := by
      fromreach hp (os (2*m+4)++L) (F++os (c+2)++FF++R) (m+2)
    have h4 : Reaches (C (os (4*m+4)++L) (2*m+4) (F++os (c+2)++FF++R))
        (C (zs (2*m+2)++os (4*m+8)++L) (c+3) R) := by
      fromreach merged (os (4*m+4)++L) R (2*m+2) c
    fromreach reach_trans (reach_trans (reach_trans h1 h2) h3) h4
  · intro L R b
    have h1 : Reaches (C (zs (2*m+2)++L) (b+2) (zs (4*m+4)++R))
        (C (os (2*m)++zs (m+2)++L) (b+m+2) (zs (2*m+4)++R)) := by
      fromreach hp (zs (m+2)++L) (zs (2*m+4)++R) b
    have h2 : Reaches (C (os (2*m)++zs (m+2)++L) (b+m+2) (zs (2*m+4)++R))
        (E (os (2*m+1)++FF++zs m++L) 2 (os (b+m+3)++zs (2*m+2)++R)) := by
      fromreach separated (os (2*m)++zs (m+2)++L) (zs (2*m+2)++R) (b+m)
    have h3 : Reaches (E (os (2*m+1)++FF++zs m++L) 2 (os (b+m+3)++zs (2*m+2)++R)) (G (zs m++L) (2*m+1) (os (b+m+3)++zs (2*m+2)++R)) := by
      fromreach canonical (zs m++L) (os (b+m+3)++zs (2*m+2)++R) (2*m+1) hm
    have h4 : Reaches (G (zs m++L) (2*m+1) (os (b+m+3)++zs (2*m+2)++R))
        (C (zs m++os (2*m+4)++L) (b+m+4) (zs (2*m)++R)) := by
      fromreach hh L (zs (2*m)++R) (b+m+1)
    have h5 : Reaches (C (zs m++os (2*m+4)++L) (b+m+4) (zs (2*m)++R))
        (C (os (4*m+4)++L) (b+2*m+4) R) := by
      fromreach hp (os (2*m+4)++L) R (b+m+2)
    fromreach reach_trans (reach_trans (reach_trans (reach_trans h1 h2) h3) h4) h5
theorem all_phases (k : Nat) : Insert (size k) ∧ Merge (size k) ∧ Process (size k) := by
  induction k with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro L R
      exact reach_trans (separated (FF++L) R 0) (canonical L (os 3++R) 1 (by decide))
    · intro L R c
      exact merged L R 0 c
    · intro L R b
      exact ⟨0,rfl⟩
  | succ k ih => exact recursive_step (size k) (size_mod k) ih.1 ih.2.1 ih.2.2
theorem padded_growth (k : Nat) (L R : List Bool) :
    Reaches (G (zs (size k+2)++L) (2*size k+1) (os (size k+3)++zs (2*size k+4)++R))
      (G L (2*size (k+1)+1) (os (size (k+1)+3)++R)) := by
  let m := size k
  have hh := (all_phases k).2.1
  have hp := (all_phases k).2.2
  have h2 : Reaches (G (zs (m+2)++L) (2*m+1) (os (m+3)++zs (2*m+4)++R))
      (C (zs m++os (2*m+4)++FF++L) (m+4) (zs (2*m+2)++R)) := by
    fromreach hh (FF++L) (zs (2*m+2)++R) (m+1)
  have h3 : Reaches (C (zs m++os (2*m+4)++FF++L) (m+4) (zs (2*m+2)++R))
      (C (os (4*m+4)++FF++L) (2*m+4) (FF++R)) := by
    fromreach hp (os (2*m+4)++FF++L) (FF++R) (m+2)
  have h4 : Reaches (C (os (4*m+4)++FF++L) (2*m+4) (FF++R))
      (E (os (4*m+5)++FF++L) 2 (os (2*m+5)++R)) := by
    fromreach separated (os (4*m+4)++FF++L) R (2*m+2)
  have hn : (4*m+5)%3 ≠ 0 := by have h := size_mod k; dsimp [m]; omega
  have h5 := canonical L (os (2*m+5)++R) (4*m+5) hn
  have h := reach_trans (reach_trans (reach_trans h2 h3) h4) h5
  change Reaches (G (zs (m+2)++L) (2*m+1) (os (m+3)++zs (2*m+4)++R)) (G L (2*(2*m+2)+1) (os (2*m+2+3)++R))
  fromreach h
#print axioms all_phases
#print axioms padded_growth
end BB6.Agent43Raw54OneRBTriple
