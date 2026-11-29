import Std

namespace H272Endpoint
set_option exponentiation.threshold 300

def aStep (a b : Int) : Option (Int × Int × Int) :=
  if b = a+3 then none
  else if a+3 < b then some (2*a+6, b-a-3, -30*a+18)
  else if b = 1 then
    if a % 4 = 2 then some (6, a+7, 2*a*a+39*a+354)
    else some (22, a-2, 2*a*a+39*a+250)
  else if b = 3 then
    if a % 4 = 2 then some (6, a+13, 2*a*a+63*a+774)
    else some (a+8, 2, a+136)
  else if b % 2 = 1 then
    if b = a+1 then some (6, a+b+2, 8*a*a+30*a+174)
    else if (a-b+5) % 4 = 2 then some (a-b+11, 2*b-4, 4*b*(a+b)-11*a+29*b+13)
    else some (a-b+19, 2*b-8, 4*b*(a+b)-19*a+37*b-29)
  else if (a-b) % 4 = 2 then some (6, a+b+7, 2*a*a+6*b*b+39*a-9*b+378)
  else some (22, a+b-2, 2*a*a+6*b*b+39*a-9*b+274)

theorem step_growth {a b a' b' r : Int}
    (h : aStep a b = some (a', b', r)) :
    a+b+3 ≤ a'+b' := by
  unfold aStep at h
  repeat' first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals first | contradiction | omega

inductive Reach : Int → Int → Int → Int → Int → Int → Prop
  | refl (a b : Int) : Reach a b a b 0 0
  | step {a b a₁ b₁ r a₂ b₂ n s : Int} :
      aStep a b = some (a₁,b₁,r) →
      Reach a₁ b₁ a₂ b₂ n s →
      Reach a b a₂ b₂ (1+n) (r+s)

theorem reach_growth {a b a' b' n r : Int} (h : Reach a b a' b' n r) :
    0 ≤ n ∧ a+b+3*n ≤ a'+b' := by
  induction h with
  | refl => omega
  | step hs _ ih =>
    have hg := step_growth hs
    omega


def Inv (a b : Int) : Prop := a % 2 = 0 ∧ 6 ≤ a ∧ 1 ≤ b

theorem step_inv {a b a' b' r : Int}
    (hi : Inv a b) (h : aStep a b = some (a', b', r)) :
    Inv a' b' := by
  rcases hi with ⟨ha, ha₆, hb₁⟩
  unfold aStep at h
  unfold Inv
  repeat' first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals first | contradiction | omega

theorem step_r_upper {a b a' b' r M : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : a+b ≤ M)
    (h : aStep a b = some (a', b', r)) :
    r ≤ 8*(M*M)+63*M+774 := by
  have haM : a ≤ M := by omega
  have hbM : b ≤ M := by omega
  have hM0 : 0 ≤ M := by omega
  have hAA : a*a ≤ M*M :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right haM ha)
      (Int.mul_le_mul_of_nonneg_left haM hM0)
  have hBB : b*b ≤ M*M :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hbM hb)
      (Int.mul_le_mul_of_nonneg_left hbM hM0)
  have hBS : b*(a+b) ≤ M*M :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hbM (by omega))
      (Int.mul_le_mul_of_nonneg_left hM hM0)
  have hMM : 0 ≤ M*M := Int.mul_nonneg hM0 hM0
  unfold aStep at h
  repeat' first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals try contradiction
  all_goals try simp only [Int.mul_assoc] at h
  all_goals omega


def costCap (M : Int) := 8*(M*M)+63*M+774

theorem reach_cost {a b a' b' n r : Int}
    (h : Reach a b a' b' n r) (hi : Inv a b)
    {M : Int} (hm : a'+b' ≤ M) :
    r ≤ n * costCap M := by
  induction h with
  | refl => simp
  | @step a b a₁ b₁ r a₂ b₂ n s hs ht ih =>
    have hg := step_growth hs
    have ⟨hn, htG⟩ := reach_growth ht
    have hi₁ := step_inv hi hs
    have hr := step_r_upper (a := a) (b := b)
      (by have := hi.2.1; omega) (by have := hi.2.2; omega)
      (M := M) (by omega) hs
    have htail := ih hi₁ hm
    unfold costCap at *
    rw [Int.add_mul, Int.one_mul]
    omega

def terminalA : Int := 1083197534374707740536733690

def M : Int := 2*terminalA+3

theorem endpoint_bound {n r st : Int}
    (h : Reach 6 1 terminalA (terminalA+3) n r)
    (clock : 6*st = 6*35 + 2*(terminalA*terminalA-36) + r
               + 6*(terminalA*terminalA+7*terminalA+41)) :
    st+2 ≤ 2^272 := by
  have hg := reach_growth h
  have hi : Inv 6 1 := by unfold Inv; decide
  have hc := reach_cost h hi (M := M) (by unfold M; omega)
  have hM : terminalA + (terminalA + 3) = M := by unfold M; omega
  have hn : n ≤ (M-7)/3 := by omega
  have hp : 0 ≤ costCap M := by decide
  have hprod := Int.mul_le_mul_of_nonneg_right hn hp
  have hr : r ≤ ((M-7)/3)*costCap M := Int.le_trans hc hprod
  have hnum : 6*35+2*(terminalA*terminalA-36)+((M-7)/3)*costCap M+
      6*(terminalA*terminalA+7*terminalA+41)+12 ≤ 6*(2^272 : Int) := by decide
  omega

#print axioms step_growth
#print axioms step_inv
#print axioms reach_growth
#print axioms step_r_upper
#print axioms reach_cost
#print axioms endpoint_bound


theorem step_growth7_or_nonpos {a b a' b' r : Int} (ha : 6 ≤ a)
    (h : aStep a b = some (a', b', r)) :
    a+b+7 ≤ a'+b' ∨ r ≤ 0 := by
  unfold aStep at h
  repeat' first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals first | contradiction | omega

theorem step_r_sharp {a b a' b' r : Int} (hi : Inv a b)
    (h : aStep a b = some (a', b', r)) :
    r ≤ 2*((a+b+40)*(a+b+40)) := by
  rcases hi with ⟨ha2, ha, hb⟩
  have hS : 0 ≤ a+b := by omega
  have hSS : 0 ≤ (a+b)*(a+b) := Int.mul_nonneg hS hS
  have hbb : 0 ≤ b*b := Int.mul_nonneg (by omega) (by omega)
  have haa : a*a ≤ (a+b)*(a+b) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
      (Int.mul_le_mul_of_nonneg_left (by omega) hS)
  have hU : b ≤ a+2 → 4*(b*(a+b)) ≤ 2*((a+b)*(a+b))+4*(a+b) := by
    intro h
    have hp := Int.mul_nonneg (show 0 ≤ a+2-b by omega) hS
    grind
  have hW : b ≤ a+2 → 2*(a*a)+6*(b*b) ≤ 2*((a+b)*(a+b))+8*b := by
    intro h
    have hp := Int.mul_nonneg (show 0 ≤ a+2-b by omega) (show 0 ≤ b by omega)
    grind
  have hT : b=a+1 → 8*(a*a) ≤ 2*((a+b)*(a+b)) := by
    intro h
    have hp := Int.mul_nonneg (show 0 ≤ a+b-2*a by omega) (show 0 ≤ a+b+2*a by omega)
    grind
  have hcap : 2*((a+b)*(a+b))+100*(a+b)+774 ≤ 2*((a+b+40)*(a+b+40)) := by
    grind
  unfold aStep at h
  repeat' first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals try contradiction
  all_goals try simp only [Int.mul_assoc] at h
  all_goals try have hle : b ≤ a+2 := by omega
  all_goals try have hu := hU hle
  all_goals try have hw := hW hle
  all_goals try have ht := hT (by omega)
  all_goals omega

def potential (s : Int) := (s+40)*(s+40)*(s+40)

theorem cube_increment {x y d : Int} (hx : 0 ≤ x) (hd : 0 ≤ d) (hxy : x+d ≤ y) :
    3*d*(x*x) ≤ y*y*y-x*x*x := by
  have hy : 0 ≤ y := by omega
  have h1 : 0 ≤ (y-x-d)*(y*y+y*x+x*x) :=
    Int.mul_nonneg (by omega)
      (by have := Int.mul_nonneg hy hy
          have := Int.mul_nonneg hy hx
          have := Int.mul_nonneg hx hx
          omega)
  have h2 : 0 ≤ d*(y-x)*(y+2*x) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have he : y*y*y-x*x*x-3*d*(x*x) =
      (y-x-d)*(y*y+y*x+x*x)+d*(y-x)*(y+2*x) := by grind
  omega

theorem step_potential {a b a' b' r : Int} (hi : Inv a b)
    (h : aStep a b = some (a', b', r)) :
    21*r ≤ 2*(potential (a'+b')-potential (a+b)) := by
  have h3 := step_growth h
  have hx : 0 ≤ a+b+40 := by have := hi.2.1; have := hi.2.2; omega
  rcases step_growth7_or_nonpos hi.2.1 h with hg | hr
  · have hu := step_r_sharp hi h
    have hp := cube_increment (x := a+b+40) (y := a'+b'+40) (d := 7) hx (by decide) (by omega)
    unfold potential
    omega
  · have hp := cube_increment (x := a+b+40) (y := a'+b'+40) (d := 0) hx (by decide) (by omega)
    unfold potential
    omega

theorem reach_potential {a b a' b' n r : Int}
    (h : Reach a b a' b' n r) (hi : Inv a b) :
    21*r ≤ 2*(potential (a'+b')-potential (a+b)) := by
  induction h with
  | refl => omega
  | @step a b a₁ b₁ r a₂ b₂ n s hs ht ih =>
    have h1 := step_potential hi hs
    have h2 := ih (step_inv hi hs)
    omega

theorem endpoint_bound_sharp {n r st : Int}
    (h : Reach 6 1 terminalA (terminalA+3) n r)
    (clock : 6*st = 6*35 + 2*(terminalA*terminalA-36) + r
               + 6*(terminalA*terminalA+7*terminalA+41)) :
    st+2 ≤ 2^267 := by
  have hp := reach_potential h (by unfold Inv; decide)
  have hn : 21*(6*35 + 2*(terminalA*terminalA-36) +
        6*(terminalA*terminalA+7*terminalA+41)+12) +
        2*(potential (terminalA+(terminalA+3))-potential (6+1)) ≤
        126*(2^267 : Int) := by decide
  omega

#print axioms step_growth7_or_nonpos
#print axioms step_r_sharp
#print axioms cube_increment
#print axioms step_potential
#print axioms reach_potential
#print axioms endpoint_bound_sharp

end H272Endpoint
