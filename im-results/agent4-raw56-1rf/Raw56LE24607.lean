import Raw56LEStutter

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent4Raw56.LE24607
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

abbrev p : PartialMachine := LEStutter.table .one true
abbrev T := rep [true]
abbrev Zs := rep [false]
abbrev K := rep [false,true,true]

theorem rep_add (w : List Bool) (a b : Nat) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem Tadd (a b : Nat) : T (a+b) = T a ++ T b := rep_add [true] a b

theorem phase77 (R : List Bool) :
    run0 p 77 ⟨4,[],Zs 6++T 3++R⟩ = some ⟨4,false::(T 4),T 10++R⟩ := rfl

theorem phase (n : Nat) (R : List Bool) :
    run0 p 77 ⟨4,[],Zs 6++T (3*(n+1))++R⟩ =
      some ⟨4,false::(T 4),true::(T (3*(n+3))++R)⟩ := by
  have h := phase77 (T (3*n)++R)
  rw [show 3*(n+1)=3+3*n by omega,Tadd]
  rw [show 3*(n+3)=9+3*n by omega,Tadd]
  simpa only [List.append_assoc] using h

theorem triples (n : Nat) (L R : List Bool) :
    run0 p (5*n) ⟨4,false::L,true::(T (3*n)++R)⟩ =
      some ⟨4,false::(K n++L),true::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 p 5 ⟨4,false::L,true::(T (3*(n+1))++R)⟩ =
        some ⟨4,false::false::true::true::L,true::(T (3*n)++R)⟩ := by
      rw [show 3*(n+1)=3+3*n by omega,Tadd]
      rfl
    have h' := join0 h (ih (false::true::true::L))
    rw [show 5+5*n=5*(n+1) by omega] at h'
    have he : K n ++ false::true::true::L = K (n+1) ++ L := by
      change rep [false,true,true] n ++ ([false,true,true]++L) =
        rep [false,true,true] (n+1) ++ L
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [he] at h'
    exact h'

theorem erase (n : Nat) (L R : List Bool) :
    run0 p n ⟨4,T n++L,R⟩ = some ⟨4,L,Zs n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 p 1 ⟨4,T (n+1)++L,R⟩ = some ⟨4,T n++L,false::R⟩ := rfl
    have h' := join0 h (ih (false::R))
    rw [show 1+n=n+1 by omega] at h'
    have he : Zs n ++ false::R = Zs (n+1) ++ R := by
      change rep [false] n ++ ([false]++R) = rep [false] (n+1) ++ R
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [he] at h'
    exact h'

theorem pop (a : Nat) (L R : List Bool) :
    run0 p (5+a) ⟨4,false::(T a++L),false::false::R⟩ =
      some ⟨4,L,Zs a++T 3++R⟩ := by
  have h : run0 p 5 ⟨4,false::(T a++L),false::false::R⟩ =
      some ⟨4,T a++L,T 3++R⟩ := rfl
  exact join0 h (erase a L (T 3++R))

theorem unwind (r m : Nat) (L R : List Bool) :
    run0 p (7*r+5+m) ⟨4,K r++false::(T m++L),false::false::R⟩ =
      some ⟨4,L,Zs m++T (3*(r+1))++R⟩ := by
  induction r generalizing R with
  | zero => exact pop m L R
  | succ r ih =>
    have h : run0 p 7
        ⟨4,false::true::true::(K r++false::(T m++L)),false::false::R⟩ =
        some ⟨4,K r++false::(T m++L),false::false::(T 3++R)⟩ :=
      pop 2 (K r++false::(T m++L)) R
    have h' := join0 h (ih (T 3++R))
    rw [show 7+(7*r+5+m)=7*(r+1)+5+m by omega] at h'
    rw [show 3*(r+1+1)=3*(r+1)+3 by omega,Tadd]
    simpa only [List.append_assoc] using h'

theorem finishNil (L : List Bool) :
    run0 p 22 ⟨4,false::false::true::true::L,[true]⟩ =
      some ⟨4,L,Zs 4++T 4⟩ := rfl

theorem finishA0 (L R : List Bool) :
    run0 p 22 ⟨4,false::false::true::true::L,[true,false,false,false,true]++R⟩ =
      some ⟨4,L,Zs 4++T 5++R⟩ := rfl

theorem finishA (k : Nat) (L R : List Bool) :
    run0 p 22 ⟨4,false::false::true::true::L,true::(Zs 3++T (3*(k+1))++R)⟩ =
      some ⟨4,L,Zs 4++T (3*(k+2)+1)++R⟩ := by
  have h := finishA0 L (T (3*k+2)++R)
  rw [show 3*(k+1)=1+(3*k+2) by omega,Tadd]
  rw [show 3*(k+2)+1=5+(3*k+2) by omega,Tadd]
  simpa only [List.append_assoc] using h

theorem passB0 (L R : List Bool) :
    run0 p 10 ⟨4,false::false::true::true::L,[true,false,false,true]++R⟩ =
      some ⟨4,false::true::true::true::L,T 4++R⟩ := rfl

theorem passB (k : Nat) (L R : List Bool) :
    run0 p 10 ⟨4,false::false::true::true::L,true::(Zs 2++T (3*(k+1)+1)++R)⟩ =
      some ⟨4,false::true::true::true::L,T (3*(k+2)+1)++R⟩ := by
  have h := passB0 L (T (3*(k+1))++R)
  rw [show 3*(k+1)+1=1+3*(k+1) by omega,Tadd]
  rw [show 3*(k+2)+1=4+3*(k+1) by omega,Tadd]
  simpa only [List.append_assoc] using h

inductive Digit where
  | a (k : Nat)
  | b (k : Nat)

def code : Digit → List Bool
  | .a k => Zs 3++T (3*(k+1))
  | .b k => Zs 2++T (3*(k+1)+1)

def word : List Digit → List Bool
  | [] => []
  | d::w => code d ++ word w

def inc : List Digit → List Digit
  | [] => [.b 0]
  | .a k::w => .b (k+1)::w
  | .b k::w => .a k::inc w

def ready (r m : Nat) (L : List Bool) (w : List Digit) : Z0 :=
  ⟨4,false::(K (r+1)++false::(T m++L)),true::word w⟩

/-- Complete carry including the implicit-blank extension case. -/
theorem carry (w : List Digit) (r m : Nat) (L : List Bool) :
    ∃ t, 0<t ∧ run0 p t (ready r m L w) =
      some ⟨4,L,Zs m++T (3*(r+1))++word (inc w)⟩ := by
  induction w generalizing r m L with
  | nil =>
    let rest := K r++false::(T m++L)
    have h := finishNil rest
    have h' := unwind r m L (Zs 2++T 4)
    refine ⟨22+(7*r+5+m),by omega,?_⟩
    simpa only [ready,word,inc,code,List.append_nil,List.append_assoc] using join0 h h'
  | cons d w ih =>
    let rest := K r++false::(T m++L)
    cases d with
    | a k =>
      have h := finishA k rest (word w)
      have h' := unwind r m L (Zs 2++T (3*(k+2)+1)++word w)
      refine ⟨22+(7*r+5+m),by omega,?_⟩
      simpa only [ready,word,inc,code,List.append_assoc] using join0 h h'
    | b k =>
      have h := passB k rest (word w)
      have hs : run0 p (5*(k+2))
          ⟨4,false::true::true::true::rest,T (3*(k+2)+1)++word w⟩ =
          some (ready k 5 rest w) := by
        have ht := triples (k+2) (T 3++rest) (word w)
        have hl : K (k+2)++(T 3++rest) =
            K (k+1)++false::(T 5++rest) := by
          rw [show k+2=k+1+1 by omega,rep_add [false,true,true] (k+1) 1]
          simp only [List.append_assoc] <;> rfl
        rw [hl] at ht
        rw [show 3*(k+2)+1=1+3*(k+2) by omega,Tadd]
        exact ht
      obtain ⟨u,hu,hr⟩ := ih k 5 rest
      have h' := unwind r m L (Zs 3++T (3*(k+1))++word (inc w))
      refine ⟨10+5*(k+2)+u+(7*r+5+m),by omega,?_⟩
      simpa only [ready,word,inc,code,List.append_assoc] using join0 (join0 (join0 h hs) hr) h'

def rootCfg (n : Nat) (w : List Digit) : Z0 :=
  ⟨4,[],Zs 6++T (3*(n+1))++word w⟩

theorem epoch (n : Nat) (w : List Digit) :
    ∃ t,0<t ∧ run0 p t (rootCfg n w)=some (rootCfg (n+1) (inc w)) := by
  have h := phase n (word w)
  have hs := triples (n+3) (T 4) (word w)
  have hl : K (n+3)++T 4 = K (n+2)++false::T 6 := by
    rw [show n+3=n+2+1 by omega,rep_add [false,true,true] (n+2) 1]
    simp only [List.append_assoc] <;> rfl
  rw [hl] at hs
  obtain ⟨u,hu,hr⟩ := carry w (n+1) 6 []
  refine ⟨77+5*(n+3)+u,by omega,?_⟩
  simpa only [rootCfg,List.append_nil] using join0 (join0 h hs) hr

theorem entry : run0 p 551 ⟨0,[],[]⟩ =
    some (rootCfg 1 [.a 0,.a 2,.b 0]) := rfl

theorem arbitraryLive (k : Nat) :
    ∃ t n w, k≤t ∧ run0 p t ⟨0,[],[]⟩=some (rootCfg n w) := by
  induction k with
  | zero => exact ⟨551,1,[.a 0,.a 2,.b 0],by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,n,w,hk,ht⟩ := ih
    obtain ⟨u,hu,he⟩ := epoch n w
    exact ⟨t+u,n+1,inc w,by omega,join0 ht he⟩

theorem live : LEStutter.Live p := by
  apply LEStutter.live_of_long
  intro k
  obtain ⟨t,n,w,ht,hr⟩ := arbitraryLive k
  exact ⟨t,rootCfg n w,ht,hr⟩

/-- Both exact frozen cylinders are nonhalting, independent of B1. -/
theorem never (b : Bool) (m : Machine) (hm : compatible (LEStutter.table .one b) m) :
    NeverHalts m := LEStutter.paired_never .one true b live m hm

#print axioms carry
#print axioms epoch
#print axioms never
end BB6.Agent4Raw56.LE24607
