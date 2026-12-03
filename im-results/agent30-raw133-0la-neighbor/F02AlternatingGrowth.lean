import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent10F02AlternatingGrowth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, some ⟨false,true,4⟩,
  some ⟨true,false,4⟩, some ⟨true,true,2⟩,
  some ⟨false,false,0⟩, some ⟨false,false,3⟩,
  some ⟨true,false,0⟩, some ⟨false,false,2⟩])

def P : List Bool := [true,false]
def Q : List Bool := [false,true]
def ones (n : Nat) : List Bool := rep [true] n

def Reach (a b : Z0) : Prop := ∃ k, run0 parent k a = some b
private theorem reach_of {a b : Z0} {k : Nat}
    (h : run0 parent k a = some b) : Reach a b := ⟨k,h⟩
private theorem reach_id (a : Z0) : Reach a a := ⟨0,rfl⟩
private theorem reach_trans {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,join0 h g⟩

private theorem rep_add' (w : List Bool) (a b : Nat) :
    rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

private theorem ones_add (a b : Nat) : ones (a+b) = ones a ++ ones b :=
  rep_add' _ _ _

private theorem double_ones (n : Nat) : rep [true,true] n = ones (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change true :: true :: rep [true,true] n = ones (2*n+2)
    rw [ih]
    rfl

private theorem ones_snoc (n : Nat) (L : List Bool) :
    ones n ++ true :: L = ones (n+1) ++ L := by
  calc
    _ = (ones n ++ [true]) ++ L := by simp only [List.append_assoc]; rfl
    _ = ([true] ++ ones n) ++ L := by
      exact congrArg (fun x : List Bool => x ++ L) (rep_snoc [true] n)
    _ = _ := rfl

private theorem prep_one (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,false::true::false::R⟩ =
      some ⟨0,false::true::true::L,false::R⟩ := rfl
private theorem prep_empty (R : List Bool) :
    run0 parent 4 ⟨0,[],false::true::false::R⟩ =
      some ⟨0,[false,true,true],false::R⟩ := rfl
private theorem prep_two (L R : List Bool) :
    run0 parent 2 ⟨0,false::L,false::false::R⟩ =
      some ⟨2,false::true::true::L,R⟩ := rfl

private theorem forward_one (L R : List Bool) :
    run0 parent 2 ⟨2,false::L,true::false::R⟩ =
      some ⟨2,false::true::false::L,R⟩ := rfl
private theorem forward (j : Nat) (L R : List Bool) :
    run0 parent (2*j) ⟨2,false::L,rep P j++R⟩ =
      some ⟨2,false::(rep P j++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append] using
    (sweepR parent 2 [false] [] P P 2 forward_one j L R)

private theorem backwards_one (L R : List Bool) :
    run0 parent 2 ⟨3,false::true::false::L,R⟩ =
      some ⟨3,false::L,false::true::R⟩ := rfl
private theorem backwards (j : Nat) (L R : List Bool) :
    run0 parent (2*j) ⟨3,false::(rep P j++L),R⟩ =
      some ⟨3,false::L,rep Q j++R⟩ := by
  simpa only [List.nil_append,List.cons_append] using
    (sweepL parent 3 [false] [] P Q 2 backwards_one j L R)

private theorem backA_one (L R : List Bool) :
    run0 parent 2 ⟨0,true::false::true::L,R⟩ =
      some ⟨0,true::L,true::false::R⟩ := rfl
private theorem backA (j : Nat) (L R : List Bool) :
    run0 parent (2*j) ⟨0,true::(rep Q j++L),R⟩ =
      some ⟨0,true::L,rep P j++R⟩ := by
  simpa only [List.nil_append,List.cons_append] using
    (sweepL parent 0 [true] [] Q P 2 backA_one j L R)

private theorem triple_bridge (L R : List Bool) :
    run0 parent 4 ⟨2,false::L,true::true::true::R⟩ =
      some ⟨3,false::true::false::L,false::R⟩ := rfl
private theorem triple_end (L R : List Bool) :
    run0 parent 3 ⟨3,false::true::true::L,false::R⟩ =
      some ⟨2,false::true::L,true::false::R⟩ := rfl

private theorem rotate_PQ (n : Nat) :
    [true] ++ rep Q n = rep P n ++ [true] :=
  rotate true [false] n

private theorem Qend (n : Nat) (R : List Bool) :
    true::(rep Q n++false::R) = rep P (n+1)++R := by
  calc
    _ = ([true] ++ rep Q n) ++ false::R := by simp only [List.append_assoc,List.cons_append,List.nil_append]
    _ = (rep P n ++ [true]) ++ false::R := by rw [rotate_PQ]
    _ = (rep P n ++ P) ++ R := by simp only [P,List.append_assoc,List.cons_append,List.nil_append]
    _ = _ := by rw [rep_snoc]; rfl

private theorem triple (j : Nat) (L R : List Bool) :
    Reach ⟨2,false::true::true::L,rep P j++true::true::true::R⟩
      ⟨2,false::true::L,rep P (j+2)++R⟩ := by
  have h1 := forward j (true::true::L) (true::true::true::R)
  have h2 := triple_bridge (rep P j++true::true::L) R
  have h3 := backwards (j+1) (true::true::L) (false::R)
  have h4 := triple_end L (true::(rep Q j++false::R))
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [Qend] at h
  exact reach_of h

private theorem triples (k j : Nat) (L R : List Bool) :
    Reach ⟨2,false::true::true::(ones k++L),rep P j++ones (3*k)++R⟩
      ⟨2,false::true::true::L,rep P (j+2*k)++R⟩ := by
  induction k generalizing j with
  | zero =>
    simpa only [Nat.add_zero,Nat.mul_zero,ones,rep,List.nil_append,List.append_nil] using
      reach_id ⟨2,false::true::true::L,rep P j++R⟩
  | succ k ih =>
    have h1 := triple j (true::(ones k++L)) (ones (3*k)++R)
    have h2 := ih (j+2)
    have h := reach_trans h1 (by simpa only [List.append_assoc] using h2)
    rw [show 3*(k+1)=3*k+3 by omega,show j+2*(k+1)=j+2+2*k by omega]
    simpa only [ones,rep,List.cons_append,List.nil_append,List.append_assoc] using h

private theorem prep (n m : Nat) :
    ∃ k, 0 < k ∧ run0 parent k
      ⟨0,[],false::(rep P (n+1)++false::ones m)⟩ =
      some ⟨2,false::ones (2*(n+1)+2),ones m⟩ := by
  have h1 := prep_empty (rep P n++false::ones m)
  have h2 : run0 parent (4*n)
      ⟨0,[false,true,true],false::(rep P n++false::ones m)⟩ =
      some ⟨0,false::(rep [true,true] n++[true,true]),false::false::ones m⟩ := by
    simpa only [List.cons_append,List.nil_append] using
      (sweepR parent 0 [false] [false] P [true,true] 4 prep_one n [true,true] (false::ones m))
  have h3 := prep_two (rep [true,true] n++[true,true]) (ones m)
  have h := join0 (join0 h1 h2) h3
  rw [double_ones] at h
  have he : ones (2*n) ++ [true,true] = ones (2*n+2) := by
    exact (ones_add (2*n) 2).symm
  rw [he] at h
  refine ⟨4+4*n+2,by omega,?_⟩
  rw [show 2*(n+1)+2=2*n+2+2 by omega]
  exact h

private theorem terminal_bridge (L : List Bool) :
    run0 parent 3 ⟨2,false::L,[]⟩ = some ⟨0,L,[false,true]⟩ := rfl
private theorem finish_bridge (L R : List Bool) :
    run0 parent 4 ⟨0,true::true::true::L,true::R⟩ =
      some ⟨0,false::L,false::false::true::R⟩ := rfl

private theorem rotate_ones (n a : Nat) :
    rep P n ++ ones (a+1) = true::(rep Q n ++ ones a) := by
  calc
    _ = (rep P n ++ [true]) ++ ones a := by simp only [List.append_assoc,List.cons_append,List.nil_append]; rfl
    _ = ([true] ++ rep Q n) ++ ones a := by rw [rotate_PQ]
    _ = _ := by simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem terminal (n a : Nat) :
    Reach ⟨2,false::(rep P (n+1)++ones (a+3)),[]⟩
      ⟨0,false::ones a,false::false::(rep P (n+1)++[false,true])⟩ := by
  have h1 := terminal_bridge (rep P (n+1)++ones (a+3))
  have h2 := backA (n+1) (ones (a+2)) [false,true]
  rw [← rotate_ones] at h2
  have h3 := finish_bridge (ones a) (false::(rep P n++[false,true]))
  exact reach_of (join0 (join0 h1 h2) h3)

private theorem forward_last (L : List Bool) :
    run0 parent 2 ⟨2,false::L,[true]⟩ =
      some ⟨2,false::true::false::L,[]⟩ := rfl

private theorem terminal_forward (j r : Nat) (hr : r ≤ 1) (L : List Bool) :
    Reach ⟨2,false::L,rep P j++ones r⟩
      ⟨2,false::(rep P (j+r)++L),[]⟩ := by
  have hcases : r=0 ∨ r=1 := by omega
  rcases hcases with h|h
  · subst r
    simpa only [Nat.add_zero,ones,rep,List.append_nil] using reach_of (forward j L [])
  · subst r
    exact reach_of (join0 (forward j L [true]) (forward_last (rep P j++L)))

private theorem refill_bridge (L R : List Bool) :
    run0 parent 3 ⟨2,false::L,false::R⟩ =
      some ⟨0,L,false::true::R⟩ := rfl

private theorem refill_middle (n a b : Nat) :
    Reach ⟨0,false::ones a,false::false::(rep P n++false::ones (b+1))⟩
      ⟨0,ones (a+2),rep P n++false::ones (b+2)⟩ := by
  have h1 := prep_two (ones a) (rep P n++false::ones (b+1))
  have h2 := forward n (ones (a+2)) (false::ones (b+1))
  have h3 := refill_bridge (rep P n++ones (a+2)) (ones (b+1))
  have h4 := backA n (ones (a+1)) (false::ones (b+2))
  rw [← rotate_ones] at h4
  exact reach_of (join0 (join0 (join0 h1 h2) h3) h4)

private theorem refill_one (n a b : Nat) :
    Reach ⟨0,false::ones (a+1),false::false::(rep P (n+1)++false::ones (b+1))⟩
      ⟨0,false::ones a,false::false::(rep P (n+1)++false::ones (b+2))⟩ := by
  have h := refill_middle (n+1) (a+1) b
  exact reach_trans h (reach_of (finish_bridge (ones a) (false::(rep P n++false::ones (b+2)))))

private theorem refill_last_bridge (R : List Bool) :
    run0 parent 5 ⟨0,[true,true],true::false::R⟩ =
      some ⟨0,[],false::true::false::true::false::R⟩ := rfl

private theorem refill_last (n b : Nat) :
    Reach ⟨0,[false],false::false::(rep P (n+1)++false::ones (b+1))⟩
      ⟨0,[],false::(rep P (n+2)++false::ones (b+2))⟩ := by
  exact reach_trans (refill_middle (n+1) 0 b)
    (reach_of (refill_last_bridge (rep P n++false::ones (b+2))))

private theorem refill_all (n a b : Nat) :
    Reach ⟨0,false::ones a,false::false::(rep P (n+1)++false::ones (b+1))⟩
      ⟨0,[],false::(rep P (n+2)++false::ones (b+a+2))⟩ := by
  induction a generalizing b with
  | zero => exact refill_last n b
  | succ a ih =>
    have h := reach_trans (refill_one n a b) (ih (b+1))
    simpa only [show b+1+a+2=b+(a+1)+2 by omega] using h

def sectionCfg (n : Nat) : Z0 :=
  ⟨0,[],false::(rep P n++false::ones (3*n/2))⟩

theorem section_growth (n : Nat) (hn : 0 < n) :
    ∃ t, 0 < t ∧ run0 parent t (sectionCfg n) = some (sectionCfg (n+1)) := by
  let k := n/2
  let r := n%2
  let a := 2*n-k-1
  have hnr : n=2*k+r := by dsimp [k,r]; omega
  have hr : r ≤ 1 := by dsimp [r]; omega
  have hm : 3*n/2=3*k+r := by omega
  have ha : k+(a+1)+2=2*n+2 := by dsimp [a]; omega
  have hb : a+2=3*(n+1)/2 := by dsimp [a]; omega
  have hn' : n-1+1=n := by omega
  obtain ⟨t,ht,hprep⟩ := prep (n-1) (3*n/2)
  rw [hn'] at hprep
  have htri := triples k 0 (ones (a+1)) (ones r)
  simp only [← ones_add,Nat.zero_add,rep,List.nil_append] at htri
  change Reach ⟨2,false::ones (k+(a+1)+2),ones (3*k+r)⟩
      ⟨2,false::ones (a+1+2),rep P (2*k)++ones r⟩ at htri
  rw [ha,← hm,show a+1+2=a+3 by omega] at htri
  have hforward := terminal_forward (2*k) r hr (ones (a+3))
  rw [← hnr] at hforward
  have hterm := terminal (n-1) a
  rw [hn'] at hterm
  have hrefill := refill_all (n-1) a 0
  rw [hn',show n-1+2=n+1 by omega] at hrefill
  simp only [Nat.zero_add] at hrefill
  rw [hb] at hrefill
  have hrest := reach_trans (reach_trans (reach_trans htri hforward) hterm) hrefill
  obtain ⟨s,hs⟩ := hrest
  exact ⟨t+s,by omega,join0 hprep hs⟩

def family (n : Nat) : Z0 := sectionCfg (n+1)
private theorem first : run0 parent 10 ⟨0,[],[]⟩ = some (family 0) := by
  decide +kernel

theorem growth_exists (n : Nat) :
    ∃ t, 0 < t ∧ run0 parent t (family n) = some (family (n+1)) :=
  section_growth (n+1) (by omega)

noncomputable def cost (n : Nat) : Nat := Classical.choose (growth_exists n)

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_growth parent family 10 cost first
    (fun n => (Classical.choose_spec (growth_exists n)).1)
    (fun n => (Classical.choose_spec (growth_exists n)).2) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms section_growth
#print axioms cover
end BB6.Agent10F02AlternatingGrowth
