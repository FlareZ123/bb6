import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace BB6.Agent43Raw54OneRBGrammar
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- 1RB0LF_1RC---_0RD0RC_1LD0LE_1RB0LA_0LB0LF, B1 hole. -/
def p : PartialMachine := FAR.fromCodes [7,20,11,24,13,9,14,16,7,0,4,20]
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
def Reaches (a b : Z0) : Prop := ∃ n, 0<n ∧ run0 p n a = some b
theorem reach_trans {a b c : Z0} (h : Reaches a b) (g : Reaches b c) : Reaches a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩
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
  exact ⟨_,by omega,join0 (join0 h₀' h₁) h₂⟩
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
  exact ⟨_,by omega,join0 (join0 (join0 (join0 (join0 h₀' h₁) h₂) h₃) h₄) h₅⟩

abbrev E' (n : Nat) (L R : List Bool) : Z0 := ⟨0,os n++L,FF++R⟩

theorem reset2 (L R : List Bool) : Reaches (E' 2 (zs 4++L) R) (C L 4 (F++R)) := ⟨19,by decide,rfl⟩
theorem reset3 (L R : List Bool) : Reaches (E' 3 (zs 4++L) R) (C L 4 (FF++R)) := ⟨20,by decide,rfl⟩
theorem pop2 (L R : List Bool) : Reaches (E' 2 (FF++os 4++L) R) (E' 3 L (TT++zs 3++R)) := ⟨9,by decide,rfl⟩
theorem pop3 (L R : List Bool) : Reaches (E' 3 (FF++os 4++L) R) (E' 3 L (TT++zs 4++R)) := ⟨10,by decide,rfl⟩

inductive RWord where
  | nil
  | small (r : RWord)
  | odd (k : Nat) (r : RWord)
  | last (k : Nat)

def left : List Nat → Nat → List Bool
  | [], a => zs a
  | g::ls, a => zs (4*g+2) ++ os 4 ++ left ls a

def right : RWord → Nat → List Bool
  | .nil, b => zs b
  | .small r, b => zs 4 ++ os 2 ++ right r b
  | .odd k r, b => zs 3 ++ os (4*k+3) ++ right r b
  | .last k, b => zs 3 ++ os (4*k+5) ++ zs b

inductive Safe (a b : Nat) : Z0 → Prop where
  | cend (m : Nat) (ls : List Nat) : Safe a b (C (left ls a) (2*m+2) (zs b))
  | cshort (m : Nat) (ls : List Nat) (rs : RWord) : Safe a b (C (left ls a) (4*m+4) (FF++TT++right rs b))
  | codd (m k : Nat) (ls : List Nat) (rs : RWord) : Safe a b (C (left ls a) (4*m+4) (F++os (4*k+3)++right rs b))
  | clast (m k : Nat) (ls : List Nat) : Safe a b (C (left ls a) (4*m+4) (F++os (4*k+5)++zs b))
  | eodd (k : Nat) (ls : List Nat) (rs : RWord) : Safe a b (E' 2 (left ls a) (os (4*k+3)++right rs b))
  | elast (k : Nat) (ls : List Nat) : Safe a b (E' 2 (left ls a) (os (4*k+5)++zs b))
  | e3 (ls : List Nat) (rs : RWord) : Safe a b (E' 3 (left ls a) (TT++right rs b))

theorem left_split (ls : List Nat) (a : Nat) (ha : 4≤a) :
    (∃ ls' a', a-4≤a' ∧ left ls a = zs 4 ++ left ls' a') ∨
    (∃ ls', left ls a = FF++os 4++left ls' a) := by
  cases ls with
  | nil =>
    left; refine ⟨[],a-4,by omega,?_⟩
    simp only [left]; rw [← rep_add]; congr 1; omega
  | cons g ls =>
    cases g with
    | zero => right; exact ⟨ls,rfl⟩
    | succ g =>
      left; refine ⟨g::ls,a,by omega,?_⟩
      simp only [left,List.append_assoc]
      rw [show 4*(g+1)+2=4+(4*g+2) by omega]
      change rep F (4+(4*g+2)) ++ (os 4 ++ left ls a) = _
      rw [rep_add,List.append_assoc]

theorem pad_split (b : Nat) (hb : 2≤b) : zs b = FF++zs (b-2) := by
  change zs b = zs 2 ++ zs (b-2)
  rw [← rep_add]; congr 1; omega

theorem right_small (r : RWord) (b : Nat) : right (.small r) b = FF++(FF++TT++right r b) := by rfl
theorem right_odd (k : Nat) (r : RWord) (b : Nat) : right (.odd k r) b = FF++(F++os (4*k+3)++right r b) := by rfl
theorem right_last (k b : Nat) : right (.last k) b = FF++(F++os (4*k+5)++zs b) := by rfl

theorem next {a b : Nat} {z : Z0} (ha : 4≤a) (hb : 4≤b) (h : Safe a b z) :
    ∃ a' b' z', a-4≤a' ∧ b-4≤b' ∧ Reaches z z' ∧ Safe a' b' z' := by
  cases h with
  | cend m ls =>
    have H := separated (left ls a) (zs (b-2)) (2*m)
    rw [← pad_split b (by omega)] at H
    by_cases hm : m%2=0
    · let k := m/2
      have he : 2*m+3=4*k+3 := by dsimp [k]; omega
      rw [he] at H
      exact ⟨a,b-2,_,by omega,by omega,H,Safe.eodd k ls .nil⟩
    · let k := m/2
      have he : 2*m+3=4*k+5 := by dsimp [k]; omega
      rw [he] at H
      exact ⟨a,b-2,_,by omega,by omega,H,Safe.elast k ls⟩
  | cshort m ls rs =>
    have H := separated (left ls a) (TT++right rs b) (4*m+2)
    rw [show 4*m+2+2=4*m+4 by omega] at H
    have hw : os (4*m+2+3) ++ (TT++right rs b) = os (4*(m+1)+3) ++ right rs b := by
      change rep T (4*m+2+3) ++ (rep T 2++right rs b) = _
      rw [← List.append_assoc,← rep_add,show 4*m+2+3+2=4*(m+1)+3 by omega]
    rw [hw] at H
    exact ⟨a,b,_,by omega,by omega,H,Safe.eodd (m+1) ls rs⟩
  | codd m k ls rs =>
    cases rs with
    | nil =>
      have H := merged (left ls a) (zs (b-2)) (4*m+2) (4*k+1)
      rw [show 4*m+2+2=4*m+4 by omega,show 4*k+1+2=4*k+3 by omega,show 4*k+1+3=2*(2*k+1)+2 by omega] at H
      refine ⟨a,b-2,_,by omega,by omega,?_,Safe.cend (2*k+1) (m::ls)⟩
      simpa only [left,right,pad_split b (by omega),List.append_assoc] using H
    | small rs =>
      have H := merged (left ls a) (FF++TT++right rs b) (4*m+2) (4*k+1)
      rw [show 4*m+2+2=4*m+4 by omega,show 4*k+1+2=4*k+3 by omega,show 4*k+1+3=4*k+4 by omega] at H
      refine ⟨a,b,_,by omega,by omega,?_,Safe.cshort k (m::ls) rs⟩
      simpa only [left,right_small,List.append_assoc] using H
    | odd j rs =>
      have H := merged (left ls a) (F++os (4*j+3)++right rs b) (4*m+2) (4*k+1)
      rw [show 4*m+2+2=4*m+4 by omega,show 4*k+1+2=4*k+3 by omega,show 4*k+1+3=4*k+4 by omega] at H
      refine ⟨a,b,_,by omega,by omega,?_,Safe.codd k j (m::ls) rs⟩
      simpa only [left,right_odd,List.append_assoc] using H
    | last j =>
      have H := merged (left ls a) (F++os (4*j+5)++zs b) (4*m+2) (4*k+1)
      rw [show 4*m+2+2=4*m+4 by omega,show 4*k+1+2=4*k+3 by omega,show 4*k+1+3=4*k+4 by omega] at H
      refine ⟨a,b,_,by omega,by omega,?_,Safe.clast k j (m::ls)⟩
      simpa only [left,right_last,List.append_assoc] using H
  | clast m k ls =>
    have H := merged (left ls a) (zs (b-2)) (4*m+2) (4*k+3)
    rw [show 4*m+2+2=4*m+4 by omega,show 4*k+3+2=4*k+5 by omega,show 4*k+3+3=2*(2*k+2)+2 by omega] at H
    refine ⟨a,b-2,_,by omega,by omega,?_,Safe.cend (2*k+2) (m::ls)⟩
    simpa only [left,pad_split b (by omega),List.append_assoc] using H
  | eodd k ls rs =>
    rcases left_split ls a ha with ⟨ls',a',ha',hl⟩ | ⟨ls',hl⟩
    · have H := reset2 (left ls' a') (os (4*k+3)++right rs b)
      rw [← hl] at H
      exact ⟨a',b,_,ha',by omega,H,Safe.codd 0 k ls' rs⟩
    · have H := pop2 (left ls' a) (os (4*k+3)++right rs b)
      rw [← hl] at H
      exact ⟨a,b,_,by omega,by omega,H,Safe.e3 ls' (.odd k rs)⟩
  | elast k ls =>
    rcases left_split ls a ha with ⟨ls',a',ha',hl⟩ | ⟨ls',hl⟩
    · have H := reset2 (left ls' a') (os (4*k+5)++zs b)
      rw [← hl] at H
      exact ⟨a',b,_,ha',by omega,H,Safe.clast 0 k ls'⟩
    · have H := pop2 (left ls' a) (os (4*k+5)++zs b)
      rw [← hl] at H
      exact ⟨a,b,_,by omega,by omega,H,Safe.e3 ls' (.last k)⟩
  | e3 ls rs =>
    rcases left_split ls a ha with ⟨ls',a',ha',hl⟩ | ⟨ls',hl⟩
    · have H := reset3 (left ls' a') (TT++right rs b)
      rw [← hl] at H
      exact ⟨a',b,_,ha',by omega,H,Safe.cshort 0 ls' rs⟩
    · have H := pop3 (left ls' a) (TT++right rs b)
      rw [← hl] at H
      exact ⟨a,b,_,by omega,by omega,H,Safe.e3 ls' (.small rs)⟩

theorem arbitrary {a b : Nat} {z : Z0} (h : Safe a b z) (k : Nat) (ha : 4*k≤a) (hb : 4*k≤b) :
    ∃ t w, k≤t ∧ run0 p t z = some w := by
  induction k generalizing a b z with
  | zero => exact ⟨0,z,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨a',b',z',ha',hb',⟨t,ht,H⟩,h'⟩ := next (by omega) (by omega) h
    obtain ⟨u,w,hu,J⟩ := ih h' (by omega) (by omega)
    exact ⟨t+u,w,by omega,join0 H J⟩

theorem seed (L R : List Bool) : run0 p 7 ⟨0,FF++L,FFF++R⟩ = some (C L 2 R) := by rfl

theorem zeros_cell (n i : Nat) : (zs n).getD i false = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

open BB6Coverage.Agent50Zipper in
theorem padded_blank (a b : Nat) : embed ⟨0,0,zs a,zs b⟩ = blank := by
  unfold embed blank
  congr 1
  funext x
  change (if x ≤ 0 then (zs a).getD (0-x).toNat false else (zs b).getD (x-0-1).toNat false) = false
  rw [zeros_cell,zeros_cell]
  split <;> rfl

open BB6Coverage.Agent50Zipper in
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,h⟩ := arbitrary (Safe.cend (a:=4*n) (b:=4*n) 0 []) n (by omega) (by omega)
  have H := join0 (seed (zs (4*n)) (zs (4*n))) h
  change run0 p (7+t) ⟨0,rep F 2++rep F (4*n),rep F 3++rep F (4*n)⟩ = some w at H
  rw [← rep_add,← rep_add] at H
  let z : Z := ⟨0,0,zs (2+4*n),zs (3+4*n)⟩
  have hz := (run_project p (7+t) z).trans H
  cases he : zrun p (7+t) z with
  | none => simp [he] at hz
  | some v =>
    have hr := zrun_sound p m hm (7+t) z v he
    have hb : embed z = blank := padded_blank _ _
    rw [hb,show 7+t=n+(7+t-n) by omega,run_append] at hr
    cases hn : run m n blank with
    | none => simp [hn] at hr
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p :=
  Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms next
#print axioms never
#print axioms cover
end BB6.Agent43Raw54OneRBGrammar
