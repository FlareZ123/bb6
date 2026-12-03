import Raw30ZeroREOneRD45Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD45
open BB6Coverage BB6Coverage.Agent31Pump

def stk (v : Nat) : List Nat → List Bool
  | [] => P (6*v+5) []
  | u::us => P (6*(u+1)) (stk v us)

inductive N0 : List Bool → Prop
  | aa : N0 (a++a)
  | lastOne : N0 (a++b++a++a)
  | more (n : Nat) (W : List Bool) : N0 W → N0 (a++B (2*(n+1))++W)

inductive Tail : List Bool → Prop
  | empty : Tail []
  | normal (n : Nat) (W : List Bool) : N0 W → Tail (B (2*n)++W)
  | specialEnd (n : Nat) : Tail (B (2*n+1)++rep a 5)
  | specialMore (n m : Nat) (W : List Bool) : N0 W →
      Tail (B (2*n+1)++rep a 3++B (2*m+1)++W)
  | block (n : Nat) (W : List Bool) : Tail W → Tail (C n++W)

theorem twoB (n : Nat) : B (2*(n+1)) = b++b++B (2*n) := by
  rw [show 2*(n+1)=2*n+2 by omega]; rfl
theorem twoOddB (n : Nat) : B (2*(n+1)+1) = b++b++B (2*n+1) := by
  rw [show 2*(n+1)+1=(2*n+1)+2 by omega]; rfl
theorem oneEven (n : Nat) : B (2*(n+1)) = b++B (2*n+1) := by
  rw [show 2*(n+1)=(2*n+1)+1 by omega]; rfl

theorem bump (v : Nat) (us : List Nat) (T : List Bool) :
    ∃ v' us', Live (Z 0 (stk v us) (b++b++T)) (Z 0 (stk v' us') T) := by
  cases us with
  | nil =>
    have h := add6 (6*v+4) [] T
    rw [show 6*v+4+7=6*(v+1)+5 by omega] at h
    exact ⟨v+1,[],h⟩
  | cons u us =>
    have h := add6 (6*u+5) (stk v us) T
    rw [show 6*u+5+1=6*(u+1) by omega,
        show 6*u+5+7=6*((u+1)+1) by omega] at h
    exact ⟨v,(u+1)::us,h⟩

theorem dSweep (us : List Nat) (v : Nat) (W : List Bool) (hw : Tail W) :
    ∃ R, Tail R ∧ Live (Z 3 (stk v us) (true::(b++W))) (Z 0 (stk 0 []) R) := by
  induction us generalizing W with
  | nil =>
    refine ⟨C v++W,Tail.block v W hw,?_⟩
    simpa only [stk,C,a,b,c,List.append_assoc,List.cons_append,List.nil_append] using dBot v (true::W)
  | cons u us ih =>
    have h : Live (Z 3 (stk v (u::us)) (true::(b++W)))
        (Z 3 (stk v us) (true::(b++C u++W))) := by
      simpa only [stk,oneEven,C,a,b,c,List.append_assoc,List.cons_append,List.nil_append] using dTop u (stk v us) (true::W)
    obtain ⟨R,hr,g⟩ := ih (C u++W) (Tail.block u W hw)
    exact ⟨R,hr,compose (by simpa only [List.append_assoc] using h) g⟩

theorem fSweep (us : List Nat) (v : Nat) (W : List Bool)
    (hw : N0 (a++b++W)) :
    ∃ R, Tail R ∧ Live (Z 5 (stk v us) (true::true::W)) (Z 0 (stk 0 []) R) := by
  induction us generalizing W with
  | nil =>
    refine ⟨B (2*v)++(a++b++W),Tail.normal v _ hw,?_⟩
    simpa only [stk,List.append_assoc] using fBot v W
  | cons u us ih =>
    let W' := B (2*u+1)++a++b++W
    have hW' : N0 (a++b++W') := by
      simpa only [W',oneEven,List.append_assoc] using N0.more u (a++b++W) hw
    obtain ⟨R,hr,g⟩ := ih W' hW'
    exact ⟨R,hr,compose (fTop u (stk v us) W) g⟩

theorem dOddStart (v : Nat) (us : List Nat) (W : List Bool)
    (hw : ∀ n, Tail (B (2*n+1)++rep a 3++W)) :
    ∃ R, Tail R ∧ Live (Z 0 (stk v us) (a++b++W)) (Z 0 (stk 0 []) R) := by
  have first : Live (Z 0 (stk v us) (a++b++W))
      (Z 3 (stk v us) (true::false::false::false::true::W)) := ⟨2,by omega,rfl⟩
  cases us with
  | nil =>
    have g : Live (Z 3 (stk v []) (true::false::false::false::true::W))
        (Z 0 (stk 0 []) (B (2*v+1)++rep a 3++W)) := by
      simpa only [stk,a,rep,List.append_assoc,List.cons_append,List.nil_append] using dBot v (false::true::W)
    exact ⟨_,hw v,compose first g⟩
  | cons u us =>
    let W' := B (2*u+1)++rep a 3++W
    have g : Live (Z 3 (stk v (u::us)) (true::false::false::false::true::W))
        (Z 3 (stk v us) (true::(b++W'))) := by
      simpa only [stk,W',oneEven,a,rep,List.append_assoc,List.cons_append,List.nil_append] using dTop u (stk v us) (false::true::W)
    obtain ⟨R,hr,k⟩ := dSweep us v W' (hw u)
    exact ⟨R,hr,compose (compose first g) k⟩

theorem grow (v : Nat) (us : List Nat) (R : List Bool) (hR : Tail R) :
    ∃ v' us' R', Tail R' ∧ Live (Z 0 (stk v us) R) (Z 0 (stk v' us') R') := by
  cases hR with
  | empty =>
    have h : Live (Z 0 (stk v us) []) (Z 5 (stk v us) (true::true::(a++a))) :=
      ⟨12,by omega,rfl⟩
    obtain ⟨T,ht,g⟩ := fSweep us v (a++a) (by simpa only [List.append_assoc] using N0.lastOne)
    exact ⟨0,[],T,ht,compose h g⟩
  | block n W hw =>
    cases n with
    | zero =>
      have h : Live (Z 0 (stk v us) (C 0++W)) (Z 0 (stk v (0::us)) W) := by
        simpa only [stk,C,B,rep,List.append_assoc,List.append_nil] using push6 (stk v us) W
      exact ⟨v,0::us,W,hw,h⟩
    | succ n =>
      obtain ⟨v',us',h⟩ := bump v us (C n++W)
      refine ⟨v',us',C n++W,Tail.block n W hw,?_⟩
      simpa only [C,twoOddB,List.append_assoc] using h
  | normal n W hw =>
    cases n with
    | succ n =>
      obtain ⟨v',us',h⟩ := bump v us (B (2*n)++W)
      exact ⟨v',us',_,Tail.normal n W hw,by simpa only [twoB,List.append_assoc] using h⟩
    | zero =>
      cases hw with
      | aa =>
        have h : Live (Z 0 (stk v us) (a++a)) (Z 3 (stk v us) (true::b)) :=
          ⟨2,by omega,rfl⟩
        obtain ⟨T,ht,g⟩ := dSweep us v [] Tail.empty
        exact ⟨0,[],T,ht,compose h (by simpa only [List.append_nil] using g)⟩
      | lastOne =>
        have hW : ∀ n, Tail (B (2*n+1)++rep a 3++(a++a)) := by
          intro n
          simpa only [rep,List.append_assoc,List.append_nil] using Tail.specialEnd n
        obtain ⟨T,ht,g⟩ := dOddStart v us (a++a) hW
        exact ⟨0,[],T,ht,by simpa only [B,rep,List.nil_append,List.append_assoc] using g⟩
      | more m W hw =>
        have hW : ∀ n, Tail (B (2*n+1)++rep a 3++(B (2*m+1)++W)) := by
          intro n
          simpa only [List.append_assoc] using Tail.specialMore n m W hw
        obtain ⟨T,ht,g⟩ := dOddStart v us (B (2*m+1)++W) hW
        exact ⟨0,[],T,ht,by simpa only [show B (2*0) = [] by rfl,List.nil_append,oneEven,List.append_assoc] using g⟩
  | specialEnd n =>
    cases n with
    | succ n =>
      obtain ⟨v',us',h⟩ := bump v us (B (2*n+1)++rep a 5)
      exact ⟨v',us',_,Tail.specialEnd n,by simpa only [twoOddB,List.append_assoc] using h⟩
    | zero =>
      have h : Live (Z 0 (stk v us) (B 1++rep a 5))
          (Z 5 (stk v us) (true::true::(B 3++a++a))) := ⟨58,by omega,rfl⟩
      have hw : N0 (a++b++(B 3++a++a)) := by
        simpa only [oneEven,List.append_assoc] using N0.more 1 (a++a) N0.aa
      obtain ⟨T,ht,g⟩ := fSweep us v (B 3++a++a) hw
      exact ⟨0,[],T,ht,compose h g⟩
  | specialMore n m W hw =>
    cases n with
    | succ n =>
      obtain ⟨v',us',h⟩ := bump v us (B (2*n+1)++rep a 3++B (2*m+1)++W)
      exact ⟨v',us',_,Tail.specialMore n m W hw,by simpa only [twoOddB,List.append_assoc] using h⟩
    | zero =>
      let U := B (2*m)++W
      have h : Live (Z 0 (stk v us) (B 1++rep a 3++b++U))
          (Z 3 (stk v us) (true::(b++C 0++U))) := ⟨38,by omega,rfl⟩
      have h' : Live (Z 0 (stk v us) (B (2*0+1)++rep a 3++B (2*m+1)++W))
          (Z 3 (stk v us) (true::(b++(C 0++U)))) := by
        simpa only [U,B,rep,List.append_assoc] using h
      obtain ⟨T,ht,g⟩ := dSweep us v (C 0++U) (Tail.block 0 U (Tail.normal m W hw))
      exact ⟨0,[],T,ht,compose h' g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t v us R, k ≤ t ∧ Tail R ∧
      run0 table t ⟨0,[],[]⟩ = some (Z 0 (stk v us) R) := by
    intro k
    induction k with
    | zero => exact ⟨74,0,[],a++a,by omega,Tail.normal 0 _ N0.aa,seed⟩
    | succ k ih =>
      obtain ⟨t,v,us,R,ht,hR,hr⟩ := ih
      obtain ⟨v',us',R',hR',s,hs,h⟩ := grow v us R hR
      exact ⟨t+s,v',us',R',by omega,hR',join0 hr h⟩
  intro n
  obtain ⟨t,v,us,R,ht,_,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (Z 0 (stk v us) R) :=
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
end BB6.Agent32Raw30ZeroREOneRD45
