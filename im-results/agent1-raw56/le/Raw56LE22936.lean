import Raw56LE1RCTransfer

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE22936
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56.LEStutter

abbrev p : PartialMachine := BB6.Agent11Raw56.LE1RCTransfer.table false
abbrev one : List Bool := [true]
abbrev zero : List Bool := [false]
abbrev tri : List Bool := [true,true,true]
abbrev block : List Bool := [true,false,true]
abbrev O (n : Nat) : List Bool := rep one n
abbrev Zs (n : Nat) : List Bool := rep zero n
abbrev T (n : Nat) : List Bool := rep tri n

def atC (L R : List Bool) : Z0 := ⟨2,R.headD false :: L,R.tail⟩
def c (L R : List Bool) : Z0 := ⟨2,true :: L,R⟩

theorem rep_add (P : List Bool) (n m : Nat) : rep P (n+m) = rep P n ++ rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

/-- Five primitive steps consume three ones and leave the fourth under C. -/
theorem scan3 (L R : List Bool) : run0 p 5 (c L (tri++R)) = some (c (block++L) R) := by rfl

/-- At a one/one-zero separator, consume two ones of the following run.
    Both F entries in these literal computations read 1. -/
theorem cross1 (L R : List Bool) : run0 p 6 (c L (false::tri++R)) = some (c (O 4++L) R) := by rfl

theorem stop2 (L R : List Bool) : run0 p 3 (c L (false::false::R)) = some (atC (tri++L) R) := by rfl

theorem stopBlank (L : List Bool) : run0 p 3 (c L []) = some (atC (tri++L) []) := by rfl

theorem erase1 (L R : List Bool) :
    run0 p 1 ⟨4,true::L,R⟩ = some ⟨4,L,false::R⟩ := by rfl

theorem erase (n : Nat) (L R : List Bool) :
    run0 p n ⟨4,O n++L,R⟩ = some ⟨4,L,Zs n++R⟩ := by
  have h := sweepL p 4 [] [] one zero 1 (by intro L R; exact erase1 L R) n L R
  simpa only [Nat.one_mul,List.nil_append] using h

theorem beginTurn (n : Nat) (L R : List Bool) :
    run0 p 4 (atC (O (n+1)++L) (false::false::R)) = some ⟨4,O n++L,tri++R⟩ := by rfl

theorem beginBlank (n : Nat) (L : List Bool) :
    run0 p 4 (atC (O (n+1)++L) []) = some ⟨4,O n++L,tri⟩ := by rfl

theorem endTurn (L R : List Bool) : run0 p 1 ⟨4,false::L,R⟩ = some (atC (true::L) R) := by rfl

theorem endBlank (R : List Bool) : run0 p 1 ⟨4,[],R⟩ = some (atC [true] R) := by rfl

theorem turn (n : Nat) (L R : List Bool) :
    run0 p (n+5) (atC (O (n+1)++false::L) (false::false::R)) =
      some (atC (true::L) (Zs n++tri++R)) := by
  have h := join0 (join0 (beginTurn n (false::L) R) (erase n (false::L) (tri++R)))
    (endTurn L (Zs n++(tri++R)))
  simpa only [List.append_assoc,show 4+n+1=n+5 by omega] using h

theorem turnEnd (n : Nat) (R : List Bool) :
    run0 p (n+5) (atC (O (n+1)) (false::false::R)) = some (atC [true] (Zs n++tri++R)) := by
  have h0 : run0 p 4 (atC (O (n+1)) (false::false::R)) = some ⟨4,O n,tri++R⟩ := by
    simpa only [List.append_nil] using beginTurn n [] R
  have h1 : run0 p n ⟨4,O n,tri++R⟩ = some ⟨4,[],Zs n++(tri++R)⟩ := by
    simpa only [List.append_nil] using erase n [] (tri++R)
  have h := join0 (join0 h0 h1) (endBlank (Zs n++(tri++R)))
  simpa only [List.append_assoc,show 4+n+1=n+5 by omega] using h

theorem turnBlank (n : Nat) (L : List Bool) :
    run0 p (n+5) (atC (O (n+1)++false::L) []) = some (atC (true::L) (Zs n++tri)) := by
  have h := join0 (join0 (beginBlank n (false::L)) (erase n (false::L) tri))
    (endTurn L (Zs n++tri))
  simpa only [show 4+n+1=n+5 by omega] using h

/-- The two final left-edge turns return to C with an extra four ones. -/
theorem special (R : List Bool) :
    run0 p 12 (atC [true] (tri++false::true::R)) = some (c [true,true] (tri++true::R)) := by rfl


def Good (g : Nat) : Prop := g%4=0 ∨ g%4=1
inductive Tail : List Bool → Prop
  | nil : Tail []
  | cons (g m : Nat) {r : List Bool} (hg : 0<g) (hm : Good g) (hr : Tail r) :
      Tail (Zs g ++ T (m+1) ++ r)

def Word (w : List Bool) : Prop := ∃ m r, Tail r ∧ w = T (m+1) ++ r

theorem word_prepend (g : Nat) (w : List Bool) (hg : Good g) (hw : Word w) :
    Word (tri ++ Zs g ++ w) := by
  obtain ⟨m,r,hr,rfl⟩ := hw
  by_cases hz : g=0
  · subst g
    exact ⟨m+1,r,hr,by simp only [rep,List.append_assoc,List.append_nil]⟩
  · exact ⟨0,Zs g++T (m+1)++r,Tail.cons g m (by omega) hg hr,by simp only [rep,List.append_nil,List.append_assoc]⟩

theorem word_tri : Word tri := ⟨0,[],Tail.nil,rfl⟩

def Epoch (z : Z0) : Prop := ∃ n tail, Tail tail ∧ z = c [true,true] (T (n+1)++tail)
def HitsEpoch (z : Z0) : Prop := ∃ k w, run0 p k z = some w ∧ Epoch w

theorem prepend {z w : Z0} {k : Nat} (h : run0 p k z = some w) (hw : HitsEpoch w) : HitsEpoch z := by
  obtain ⟨l,v,hl,hv⟩ := hw
  exact ⟨k+l,v,join0 h hl,hv⟩

theorem zeros2 (g : Nat) : Zs (g+2) = false::false::Zs g := by
  rw [show g+2=2+g by omega]
  exact rep_add zero 2 g

theorem finish_return (W : List Bool) (hw : Word W) : HitsEpoch (atC [true] (Zs 3++W)) := by
  obtain ⟨m,t,ht,rfl⟩ := hw
  have h1 := turnEnd 0 (false::(T (m+1)++t))
  have h2 := special (true::true::(T m++t))
  have h : run0 p 17 (atC [true] (Zs 3++(T (m+1)++t))) =
      some (c [true,true] (T ((m+1)+1)++t)) := by
    exact join0 h1 h2
  exact ⟨17,_,h,⟨m+1,t,ht,rfl⟩⟩

theorem bottom_return (g : Nat) (W : List Bool) (hg : Good g) (hw : Word W) :
    HitsEpoch (atC (O 4) (Zs (g+2)++W)) := by
  have h := turnEnd 3 (Zs g++W)
  rw [zeros2] 
  simp only [List.cons_append]
  exact prepend h (finish_return _ (word_prepend g W hg hw))

inductive Rest : List Bool → Prop
  | base : Rest (false::tri)
  | more (a : Nat) {r : List Bool} (hr : Rest r) : Rest (false::O (2+4*a)++r)

theorem unwind (r : List Bool) (hr : Rest r) : ∀ u g W, Good u → Good g → Word W →
    HitsEpoch (atC (O (u+3)++r) (Zs (g+2)++W)) := by
  induction hr with
  | base =>
    intro u g W hu hg hw
    have h := turn (u+2) tri (Zs g++W)
    rw [show true::tri = O 4 by rfl] at h
    rw [zeros2]
    simp only [List.cons_append]
    exact prepend h (by simpa only [List.append_assoc] using bottom_return u _ hu (word_prepend g W hg hw))
  | @more a r hr ih =>
    intro u g W hu hg hw
    have h := turn (u+2) (O (2+4*a)++r) (Zs g++W)
    have heq : true::(O (2+4*a)++r) = O (4*a+3)++r := by
      rw [show 4*a+3=(2+4*a)+1 by omega]
      rfl
    rw [heq] at h
    rw [zeros2]
    simp only [List.cons_append]
    exact prepend h (by simpa only [List.append_assoc] using ih (4*a) u _ (by unfold Good; omega) hu (word_prepend g W hg hw))

theorem unwind_blank (a : Nat) (r : List Bool) (hr : Rest r) :
    HitsEpoch (atC (O ((1+4*a)+3)++r) []) := by
  cases hr with
  | base =>
    exact prepend (turnBlank ((1+4*a)+2) tri)
      (bottom_return (1+4*a) tri (by unfold Good; omega) word_tri)
  | @more b r hr =>
    have h := turnBlank ((1+4*a)+2) (O (2+4*b)++r)
    have heq : true::(O (2+4*b)++r) = O (4*b+3)++r := by
      rw [show 4*b+3=(2+4*b)+1 by omega]
      rfl
    rw [heq] at h
    exact prepend h (unwind r hr (4*b) (1+4*a) tri (by unfold Good; omega) (by unfold Good; omega) word_tri)

theorem scanMany (n a : Nat) (r R : List Bool) (hr : Rest r) :
    ∃ b s k, Rest s ∧ run0 p k (c (O (1+4*a)++r) (T n++R)) =
      some (c (O (1+4*b)++s) R) := by
  induction n generalizing a r with
  | zero => exact ⟨a,r,0,hr,rfl⟩
  | succ n ih =>
    let s := false::O (2+4*a)++r
    have hs : Rest s := Rest.more a hr
    obtain ⟨b,t,k,ht,hk⟩ := ih 0 s hs
    have h0 := scan3 (O (1+4*a)++r) (T n++R)
    have hL : block++(O (1+4*a)++r) = O (1+4*0)++s := by
      dsimp only [s]
      rw [show 2+4*a=(1+4*a)+1 by omega]
      rfl
    rw [hL] at h0
    exact ⟨b,t,5+k,ht,by simpa only [rep,List.append_assoc] using join0 h0 hk⟩

theorem scan_to_epoch (R : List Bool) (hR : Tail R) : ∀ n a r, Rest r →
    HitsEpoch (c (O (1+4*a)++r) (T n++R)) := by
  induction hR with
  | nil =>
    intro n a r hr
    obtain ⟨b,s,k,hs,hscan⟩ := scanMany n a r [] hr
    have h := stopBlank (O (1+4*b)++s)
    have hL : tri++(O (1+4*b)++s) = O ((1+4*b)+3)++s := by
      rw [show (1+4*b)+3=3+(1+4*b) by omega]
      change O 3 ++ (O (1+4*b)++s) = O (3+(1+4*b))++s
      rw [← List.append_assoc]
      exact congrArg (· ++ s) (rep_add one 3 (1+4*b)).symm
    rw [hL] at h
    exact prepend hscan (prepend h (unwind_blank b s hs))
  | @cons g m R hg hgood hR ih =>
    intro n a r hr
    obtain ⟨b,s,k,hs,hscan⟩ := scanMany n a r (Zs g++T (m+1)++R) hr
    apply prepend hscan
    by_cases h1 : g=1
    · subst g
      have h := cross1 (O (1+4*b)++s) (T m++R)
      have hL : O 4++(O (1+4*b)++s) = O (1+4*(b+1))++s := by
        rw [←List.append_assoc]
        have h : O 4 ++ O (1+4*b) = O (1+4*(b+1)) := by
          rw [←rep_add one 4 (1+4*b)]
          congr 1
          omega
        rw [h]
      rw [hL] at h
      exact prepend h (ih m (b+1) s hs)
    · have h4 : 4≤g := by unfold Good at hgood; omega
      have hgm : Good (g-4) := by unfold Good at *; omega
      have heq : Zs g++T (m+1)++R = false::false::(Zs ((g-4)+2)++(T (m+1)++R)) := by
        have hg' := zeros2 ((g-4)+2)
        rw [show (g-4)+2+2=g by omega] at hg'
        rw [hg']
        simp only [List.cons_append,List.append_assoc]
      have h := stop2 (O (1+4*b)++s) (Zs ((g-4)+2)++(T (m+1)++R))
      have hL : tri++(O (1+4*b)++s) = O ((1+4*b)+3)++s := by
        rw [show (1+4*b)+3=3+(1+4*b) by omega]
        change O 3 ++ (O (1+4*b)++s) = O (3+(1+4*b))++s
        rw [← List.append_assoc]
        exact congrArg (· ++ s) (rep_add one 3 (1+4*b)).symm
      rw [hL] at h
      rw [heq]
      exact prepend h (unwind s hs (1+4*b) (g-4) _ (by unfold Good; omega) hgm ⟨m,R,hR,rfl⟩)

theorem epochStep (z : Z0) (hz : Epoch z) : ∃ k w, 0<k ∧ run0 p k z = some w ∧ Epoch w := by
  obtain ⟨n,tail,ht,rfl⟩ := hz
  have h := scan3 [true,true] (T n++tail)
  obtain ⟨k,w,hk,hw⟩ := scan_to_epoch tail ht n 0 (false::tri) Rest.base
  exact ⟨5+k,w,by omega,by simpa only [rep,List.append_assoc] using join0 h hk,hw⟩

theorem entry : run0 p 580 ⟨0,[],[]⟩ = some (c [true,true] (T 5++Zs 4++T 2++Zs 4++T 1++Zs 5++T 1)) := by decide

theorem entry_epoch : Epoch (c [true,true] (T 5++Zs 4++T 2++Zs 4++T 1++Zs 5++T 1)) := by
  refine ⟨4,Zs 4++T 2++(Zs 4++T 1++(Zs 5++T 1++[])),?_,?_⟩
  · exact Tail.cons 4 1 (by decide) (by unfold Good; decide) (Tail.cons 4 0 (by decide) (by unfold Good; decide) (Tail.cons 5 0 (by decide) (by unfold Good; decide) Tail.nil))
  · simp only [List.append_assoc,List.append_nil]


theorem live_all : Live p := by
  apply live_of_long
  have H : ∀ k, ∃ n z, k≤n ∧ run0 p n root = some z ∧ Epoch z := by
    intro k
    induction k with
    | zero => exact ⟨580,_,by omega,entry,entry_epoch⟩
    | succ k ih =>
      obtain ⟨n,z,hn,hz,he⟩ := ih
      obtain ⟨l,w,hl,hw,hwe⟩ := epochStep z he
      exact ⟨n+l,w,by omega,join0 hz hw,hwe⟩
  intro k
  obtain ⟨n,z,hn,hz,_⟩ := H k
  exact ⟨n,z,hn,hz⟩

abbrev table : PartialMachine := p
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := live_never p live_all m hm

#print axioms epochStep
#print axioms never
end BB6.Agent11Raw56.LE22936

namespace BB6.Agent11Raw56.LE22926
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table : PartialMachine := BB6.Agent11Raw56.LE1RCTransfer.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent11Raw56.LE1RCTransfer.universal_transfer BB6.Agent11Raw56.LE22936.never m hm
#print axioms never
end BB6.Agent11Raw56.LE22926
