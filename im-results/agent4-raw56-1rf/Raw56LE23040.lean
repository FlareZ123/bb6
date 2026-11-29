import Raw56LEStutter

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE23040
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Frozen global Raw56 E0=1RC leaf 23040. B1 remains arbitrary. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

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

theorem Klast (n : Nat) (R : List Bool) :
    K (n+1) ++ R = K n ++ (false::true::true::R) := by
  change rep [false,true,true] (n+1) ++ R = rep [false,true,true] n ++ ([false,true,true]++R)
  rw [← List.append_assoc,rep_snoc] <;> rfl

theorem phase70 (R : List Bool) :
    run0 table 70 ⟨4,[],Zs 5++T 3++R⟩ = some ⟨4,false::(T 3),T 10++R⟩ := by rfl

theorem phase (n : Nat) (R : List Bool) :
    run0 table 70 ⟨4,[],Zs 5++T (3*(n+1))++R⟩ =
      some ⟨4,false::(T 3),true::(T (3*(n+3))++R)⟩ := by
  have h := phase70 (T (3*n)++R)
  rw [show 3*(n+1)=3+3*n by omega,Tadd 3 (3*n)]
  rw [show 3*(n+3)=9+3*n by omega,Tadd 9 (3*n)]
  simpa only [List.append_assoc, T, Zs, K, rep, List.cons_append, List.nil_append] using h

theorem triples (n : Nat) (L R : List Bool) :
    run0 table (5*n) ⟨4,false::L,true::(T (3*n)++R)⟩ =
      some ⟨4,false::(K n++L),true::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 5 ⟨4,false::L,true::(T (3*(n+1))++R)⟩ =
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
    run0 table n ⟨4,T n++L,R⟩ = some ⟨4,L,Zs n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 1 ⟨4,T (n+1)++L,R⟩ = some ⟨4,T n++L,false::R⟩ := by rfl
    have h' := join0 h (ih (false::R))
    rw [show 1+n=n+1 by omega] at h'
    have he : Zs n ++ false::R = Zs (n+1) ++ R := by
      change rep [false] n ++ ([false]++R) = rep [false] (n+1) ++ R
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [he] at h'
    exact h'

theorem pop (a : Nat) (L R : List Bool) :
    run0 table (5+a) ⟨4,false::(T a++L),false::false::R⟩ =
      some ⟨4,L,Zs a++T 3++R⟩ := by
  have h : run0 table 5 ⟨4,false::(T a++L),false::false::R⟩ =
      some ⟨4,T a++L,T 3++R⟩ := by rfl
  simpa only [List.append_assoc] using join0 h (erase a L (T 3++R))

theorem unwind (r m : Nat) (L R : List Bool) :
    run0 table (7*r+5+m) ⟨4,K r++false::(T m++L),false::false::R⟩ =
      some ⟨4,L,Zs m++T (3*(r+1))++R⟩ := by
  induction r generalizing R with
  | zero => exact pop m L R
  | succ r ih =>
    have h : run0 table 7
        ⟨4,false::true::true::(K r++false::(T m++L)),false::false::R⟩ =
        some ⟨4,K r++false::(T m++L),false::false::(T 3++R)⟩ :=
      pop 2 (K r++false::(T m++L)) R
    have h' := join0 h (ih (T 3++R))
    rw [show 7+(7*r+5+m)=7*(r+1)+5+m by omega] at h'
    rw [show 3*(r+1+1)=3*(r+1)+3 by omega,Tadd]
    simpa only [List.append_assoc, T, Zs, K, rep, List.cons_append, List.nil_append] using h'

theorem finishA0 (L R : List Bool) :
    run0 table 18 ⟨4,false::false::true::true::L,[true,false,false]++R⟩ =
      some ⟨4,L,Zs 3++T 4++R⟩ := rfl

theorem finishA (k : Nat) (L R : List Bool) :
    run0 table 18 ⟨4,false::false::true::true::L,true::(Zs 2++T (3*(k+1))++R)⟩ =
      some ⟨4,L,Zs 3++T (3*(k+2)+1)++R⟩ := by
  have h := finishA0 L (T (3*(k+1))++R)
  rw [show 3*(k+2)+1=4+3*(k+1) by omega,Tadd 4 (3*(k+1))]
  simpa only [T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using h

theorem passB0 (L R : List Bool) :
    run0 table 7 ⟨4,false::false::true::true::L,[true,false]++R⟩ =
      some ⟨4,false::true::true::L,T 3++R⟩ := rfl

theorem passB (k : Nat) (L R : List Bool) :
    run0 table 7 ⟨4,false::false::true::true::L,true::(Zs 1++T (3*(k+1)+1)++R)⟩ =
      some ⟨4,false::true::true::L,true::(T (3*(k+2))++R)⟩ := by
  have h := passB0 L (T (3*(k+1)+1)++R)
  rw [show 3*(k+2)=3+3*(k+1) by omega,Tadd 3 (3*(k+1))]
  -- Pull the extra trailing one to the front of the uniform one-run.
  have he : T (3*(k+1)+1) = true::T (3*(k+1)) := by
    rw [show 3*(k+1)+1=1+3*(k+1) by omega,Tadd 1 (3*(k+1))]
    rfl
  rw [he] at h
  simpa only [T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using h

theorem terminalD (L : List Bool) :
    run0 table 48 ⟨4,false::(K 3++T 2++L),T 2⟩ =
      some ⟨4,L,Zs 4++T 9++Zs 2++T 4⟩ := rfl

inductive Tail where
  | c
  | d
  | a (k : Nat) (w : Tail)
  | b (k : Nat) (w : Tail)

def word : Tail → List Bool
  | .c => Zs 2++T 4
  | .d => Zs 1++T 8
  | .a k w => Zs 2++T (3*(k+1))++word w
  | .b k w => Zs 1++T (3*(k+1)+1)++word w

def inc : Tail → Tail
  | .c => .d
  | .d => .a 2 .c
  | .a k w => .b (k+1) w
  | .b k w => .a k (inc w)

def ready (r m : Nat) (L : List Bool) (w : Tail) : Z0 :=
  ⟨4,false::(K (r+1)++false::(T m++L)),true::word w⟩

/-- The carry may flip terminal C/D or create an additional digit. -/
theorem carry (w : Tail) (r m : Nat) (L : List Bool) :
    ∃ t,0<t ∧ run0 table t (ready r m L w) =
      some ⟨4,L,Zs m++T (3*(r+1))++word (inc w)⟩ := by
  induction w generalizing r m L with
  | c =>
    let rest := K r++false::(T m++L)
    have h := finishA0 rest (T 4)
    have h' := unwind r m L (Zs 1++T 8)
    refine ⟨18+(7*r+5+m),by omega,?_⟩
    simpa only [ready,word,inc,rest,T,Zs,K,rep,List.cons_append,List.nil_append,List.append_nil,List.append_assoc] using join0 h h'
  | d =>
    let rest := K r++false::(T m++L)
    have h := passB0 rest (T 8)
    have hs := triples 3 (T 2++rest) [true]
    have hsd : run0 table 15 ⟨4,false::true::true::rest,T 11⟩ =
        some ⟨4,false::(K 3++T 2++rest),T 2⟩ := by
      simpa only [T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using hs
    have hd := terminalD rest
    have h' := unwind r m L (Zs 2++T 9++Zs 2++T 4)
    refine ⟨7+15+48+(7*r+5+m),by omega,?_⟩
    simpa only [ready,word,inc,rest,T,Zs,K,rep,List.cons_append,List.nil_append,List.append_nil,List.append_assoc] using join0 (join0 (join0 h hsd) hd) h'
  | a k w ih =>
    let rest := K r++false::(T m++L)
    have h := finishA k rest (word w)
    have h' := unwind r m L (Zs 1++T (3*(k+2)+1)++word w)
    refine ⟨18+(7*r+5+m),by omega,?_⟩
    simpa only [ready,word,inc,rest,T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using join0 h h'
  | b k w ih =>
    let rest := K r++false::(T m++L)
    have h := passB k rest (word w)
    have hs : run0 table (5*(k+2))
        ⟨4,false::true::true::rest,true::(T (3*(k+2))++word w)⟩ =
          some (ready k 4 rest w) := by
      have ht := triples (k+2) (T 2++rest) (word w)
      have hl : K (k+2)++(T 2++rest) = K (k+1)++false::(T 4++rest) := by
        simpa only [T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using Klast (k+1) (T 2++rest)
      rw [hl] at ht
      exact ht
    obtain ⟨u,hu,hr⟩ := ih k 4 rest
    have h' := unwind r m L (Zs 2++T (3*(k+1))++word (inc w))
    refine ⟨7+5*(k+2)+u+(7*r+5+m),by omega,?_⟩
    simpa only [ready,word,inc,rest,T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using join0 (join0 (join0 h hs) hr) h'

def rootCfg (n : Nat) (w : Tail) : Z0 :=
  ⟨4,[],Zs 5++T (3*(n+1))++word w⟩

theorem epoch (n : Nat) (w : Tail) :
    ∃ t,0<t ∧ run0 table t (rootCfg n w)=some (rootCfg (n+1) (inc w)) := by
  have h := phase n (word w)
  have hs := triples (n+3) (T 3) (word w)
  have hl : K (n+3)++T 3 = K (n+2)++false::T 5 := by
    simpa only [T,Zs,K,rep,List.cons_append,List.nil_append,List.append_assoc] using Klast (n+2) (T 3)
  rw [hl] at hs
  obtain ⟨u,hu,hr⟩ := carry w (n+1) 5 []
  refine ⟨70+5*(n+3)+u,by omega,?_⟩
  simpa only [rootCfg,ready,List.append_nil,List.append_assoc] using join0 (join0 h hs) hr

theorem entry : run0 table 134 ⟨0,[],[]⟩ = some (rootCfg 1 .c) := rfl

theorem arbitraryLive (k : Nat) :
    ∃ t n w, k≤t ∧ run0 table t ⟨0,[],[]⟩=some (rootCfg n w) := by
  induction k with
  | zero => exact ⟨134,1,.c,by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,n,w,hk,ht⟩ := ih
    obtain ⟨u,hu,he⟩ := epoch n w
    exact ⟨t+u,n+1,inc w,by omega,join0 ht he⟩

theorem live : LEStutter.Live table := by
  apply LEStutter.live_of_long
  intro k
  obtain ⟨t,n,w,ht,hr⟩ := arbitraryLive k
  exact ⟨t,rootCfg n w,ht,hr⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  LEStutter.live_never table live m hm

#print axioms carry
#print axioms epoch
#print axioms never
end BB6.Agent4Raw56.LE23040
