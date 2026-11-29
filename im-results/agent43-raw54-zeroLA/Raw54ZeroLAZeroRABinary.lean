import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace BB6.Agent43Raw54ZeroRABinary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

/-- 1RB1LF_1RC1LB_0RD0RC_1LD0LE_0RA0LA_0LB---, F1 hole. -/
def p : PartialMachine := FAR.fromCodes [7,22,11,6,13,9,14,16,1,0,4,24]
abbrev F : List Bool := [false]
abbrev T : List Bool := [true]
abbrev FF : List Bool := [false,false]
abbrev TT : List Bool := [true,true]
abbrev FFF : List Bool := [false,false,false]
abbrev TTT : List Bool := [true,true,true]
abbrev zs (n : Nat) := rep F n
abbrev os (n : Nat) := rep T n
theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem scanC (L R : List Bool) : run0 p 1 ⟨2,T++L,T++R⟩ = some ⟨2,T++F++L,R⟩ := by rfl
theorem scanD (L R : List Bool) : run0 p 1 ⟨3,F++L,R⟩ = some ⟨3,L,T++R⟩ := by rfl
theorem scanB (L R : List Bool) : run0 p 1 ⟨1,T++L,R⟩ = some ⟨1,L,T++R⟩ := by rfl

theorem grow (n : Nat) (L R : List Bool) :
    run0 p (2*(n+2)+14) ⟨0,FF++L,FF++os (n+2)++FF++R⟩ =
      some ⟨0,T++F++L,FF++os (n+4)++R⟩ := by
  have h₀ : run0 p 9 ⟨0,FF++L,FF++os (n+2)++FF++R⟩ = some ⟨2,T++TTT++F++L,os (n+1)++FF++R⟩ := by
    simp only [os,rep,List.append_assoc,List.cons_append,List.nil_append]; rfl
  have h₁ : run0 p (n+1) ⟨2,T++TTT++F++L,os (n+1)++FF++R⟩ = some ⟨2,T++zs (n+1)++TTT++F++L,FF++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepR p 2 T [] T F 1 scanC (n+1) (TTT++F++L) (FF++R)
  have h₂ : run0 p 2 ⟨2,T++zs (n+1)++TTT++F++L,FF++R⟩ = some ⟨3,zs (n+4)++TTT++F++L,R⟩ := by
    simp only [zs,rep,List.append_assoc,List.cons_append,List.nil_append]; rfl
  have h₃ : run0 p (n+4) ⟨3,zs (n+4)++TTT++F++L,R⟩ = some ⟨3,TTT++F++L,os (n+4)++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepL p 3 [] [] F T 1 scanD (n+4) (TTT++F++L) R
  have h₄ : run0 p 2 ⟨3,TTT++F++L,os (n+4)++R⟩ = some ⟨0,T++F++L,FF++os (n+4)++R⟩ := by rfl
  simpa only [show 9+(n+1)+2+(n+4)+2=2*(n+2)+14 by omega] using join0 (join0 (join0 (join0 h₀ h₁) h₂) h₃) h₄

theorem carry (k : Nat) (L R : List Bool) :
    run0 p (k+1) ⟨1,F++L,os k++F++T++R⟩ = some ⟨2,F++zs k++T++L,T++R⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    have h₀ : run0 p 1 ⟨1,F++L,os (k+1)++F++T++R⟩ = some ⟨2,TT++L,os k++F++T++R⟩ := by rfl
    have h₁ : run0 p k ⟨2,TT++L,os k++F++T++R⟩ = some ⟨2,T++zs k++T++L,F++T++R⟩ := by
      change run0 p k ⟨2,T++T++L,os k++F++T++R⟩ = some ⟨2,T++zs k++T++L,F++T++R⟩
      simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepR p 2 T [] T F 1 scanC k (T++L) (F++T++R)
    have h₂ : run0 p 1 ⟨2,T++zs k++T++L,F++T++R⟩ = some ⟨2,F++zs (k+1)++T++L,T++R⟩ := by
      simp only [zs,rep,List.append_assoc,List.cons_append,List.nil_append]; rfl
    simpa only [show 1+k+1=k+1+1 by omega] using join0 (join0 h₀ h₁) h₂

theorem increment (k : Nat) (L R : List Bool) :
    run0 p (2*k+6) ⟨0,T++F++os k++F++L,R⟩ = some ⟨0,FF++zs k++T++L,R⟩ := by
  have h₀ : run0 p 2 ⟨0,T++F++os k++F++L,R⟩ = some ⟨1,os k++F++L,F++T++R⟩ := by rfl
  have h₁ : run0 p k ⟨1,os k++F++L,F++T++R⟩ = some ⟨1,F++L,os k++F++T++R⟩ := by
    simpa only [List.nil_append,List.append_assoc,Nat.one_mul] using sweepL p 1 [] [] T T 1 scanB k (F++L) (F++T++R)
  have h₂ := carry k L R
  have h₃ : run0 p 3 ⟨2,F++zs k++T++L,T++R⟩ = some ⟨0,FF++zs k++T++L,R⟩ := by rfl
  simpa only [show 2+k+(k+1)+3=2*k+6 by omega] using join0 (join0 (join0 h₀ h₁) h₂) h₃

theorem digit_split (ds : List Bool) (a : Nat) (ha : 0<a) :
    ∃ k ds' a', a-1≤a' ∧ ds++zs a = os k++F++ds'++zs a' := by
  induction ds with
  | nil =>
    refine ⟨0,[],a-1,by omega,?_⟩
    cases a with
    | zero => omega
    | succ a => rfl
  | cons x ds ih =>
    cases x with
    | false => exact ⟨0,ds,a,by omega,rfl⟩
    | true =>
      obtain ⟨k,ds',a',h,e⟩ := ih
      refine ⟨k+1,ds',a',h,?_⟩
      change T++(ds++zs a) = _
      rw [e]; simp only [os,rep,List.append_assoc]

theorem arbitrary (k n a b : Nat) (ds : List Bool) (ha : k≤a) (hb : 2*k≤b) :
    ∃ t w, k≤t ∧ run0 p t ⟨0,FF++ds++zs a,FF++os (n+2)++zs b⟩ = some w := by
  induction k generalizing n a b ds with
  | zero => exact ⟨0,_,by omega,rfl⟩
  | succ k ih =>
    have eb : zs b = FF++zs (b-2) := by
      change rep F b = rep F 2++rep F (b-2)
      rw [← rep_add]; congr 1; omega
    obtain ⟨j,ds',a',h,e⟩ := digit_split ds a (by omega)
    have H := grow n (ds++zs a) (zs (b-2))
    have J := increment j (ds'++zs a') (FF++os (n+4)++zs (b-2))
    simp only [List.append_assoc] at e J H
    rw [← e] at J
    have G := join0 H J
    have G' : run0 p (2*(n+2)+14+(2*j+6)) ⟨0,FF++ds++zs a,FF++os (n+2)++zs b⟩ =
      some ⟨0,FF++(zs j++T++ds')++zs a',FF++os (n+2+2)++zs (b-2)⟩ := by
      simpa only [eb,List.append_assoc,show n+2+2=n+4 by omega] using G
    obtain ⟨u,w,hu,U⟩ := ih (n+2) a' (b-2) (zs j++T++ds') (by omega) (by omega)
    exact ⟨_,w,by omega,join0 G' U⟩

theorem seed (L R : List Bool) : run0 p 7 ⟨0,FFF++L,FFF++R⟩ = some ⟨0,FF++L,FF++TT++R⟩ := by rfl
theorem zeros_cell (n i : Nat) : (zs n).getD i false = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem padded_blank (a b : Nat) : embed ⟨0,0,zs a,zs b⟩ = blank := by
  unfold embed blank
  congr 1
  funext x
  change (if x ≤ 0 then (zs a).getD (0-x).toNat false else (zs b).getD (x-0-1).toNat false) = false
  rw [zeros_cell,zeros_cell]
  split <;> rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,h⟩ := arbitrary n 0 n (2*n) [] (by omega) (by omega)
  have H := join0 (seed (zs n) (zs (2*n))) h
  change run0 p (7+t) ⟨0,rep F 3++rep F n,rep F 3++rep F (2*n)⟩ = some w at H
  rw [← rep_add,← rep_add] at H
  let z : Z := ⟨0,0,zs (3+n),zs (3+2*n)⟩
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
#print axioms grow
#print axioms increment
#print axioms never
#print axioms cover
end BB6.Agent43Raw54ZeroRABinary
