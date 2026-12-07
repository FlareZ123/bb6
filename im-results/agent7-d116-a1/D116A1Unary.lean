import D116A1Gate
import D116A1Phases
set_option maxHeartbeats 0
namespace BB6.Agent7D116A1Unary
open BB6Coverage BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Phases
open BB6.Agent7D116A1Gate

/-- Two exact unary stacks, nearest symbol first; X is an internal transfer mode. -/
structure UConfig where
  m : Char
  l : List Char
  r : List Char
  deriving DecidableEq, Repr
structure Rule where
  m : Char
  n : Char
  a : List Char
  b : List Char
  c : List Char
  d : List Char
  deriving DecidableEq, Repr

def rules : List Rule := [
  ⟨'A','A',[],['r','r','r','c'],['l','l','l','b'],[]⟩,
  ⟨'A','A',[],['r','c','r','c'],['l','l','l','b'],[]⟩,
  ⟨'A','A',[],['r','c','r','r','r','c'],['l','b','l','l','l','b'],[]⟩,
  ⟨'A','E',[],['r','r','c'],[],['r','c','c']⟩,
  ⟨'A','E',[],['r','r','r','r'],[],['r','c','r','r']⟩,
  ⟨'A','E',[],['$'],[],['r','c','$']⟩,
  ⟨'A','E',[],['r','c','c','r'],[],['r','r','r','r']⟩,
  ⟨'A','E',[],['r','c','c','c'],[],['r','r','r','c']⟩,
  ⟨'A','E',[],['r','c','c','$'],[],['$']⟩,
  ⟨'E','E',['l','b'],[],[],['r','c']⟩,
  ⟨'E','X',['l','l','l'],[],[],['r','r','r','c']⟩,
  ⟨'X','X',['l'],[],[],['r']⟩,
  ⟨'X','E',['b'],[],[],[]⟩,
  ⟨'E','A',['#'],[],['l','b','#'],[]⟩,
  ⟨'A','A',['l'],['r','c','r','r','c'],['l','b','l','l'],['r','c']⟩,
  ⟨'A','A',['l'],['r','c','r','r','r','r'],['l','b','l','l'],['r','r','r']⟩,
  ⟨'A','A',['l'],['r','c','$'],['l','b','l','l'],['$']⟩,
  ⟨'E','A',['l','l','b','l'],[],['l','b','l','l'],[]⟩,
  ⟨'A','A',['#'],['r','c','r','r','c'],['l','b','l','b','#'],['r','c']⟩,
  ⟨'A','A',['#'],['r','c','r','r','r','r'],['l','b','l','b','#'],['r','r','r']⟩,
  ⟨'A','A',['#'],['r','c','$'],['l','b','l','b','#'],['$']⟩,
  ⟨'E','A',['l','l','b','#'],[],['l','b','l','b','#'],[]⟩
]

inductive UStep : UConfig → UConfig → Prop
  | apply (t : Rule) (h : t ∈ rules) (L R : List Char) :
      UStep ⟨t.m,t.a++L,t.b++R⟩ ⟨t.n,t.c++L,t.d++R⟩
inductive Star : UConfig → UConfig → Prop
  | refl (t) : Star t t
  | next {t u v} : UStep t u → Star u v → Star t v

theorem one (t : Rule) (h : t ∈ rules) (L R : List Char) :
    Star ⟨t.m,t.a++L,t.b++R⟩ ⟨t.n,t.c++L,t.d++R⟩ :=
  .next (.apply t h L R) (.refl _)
theorem join {t u v} (h : Star t u) (k : Star u v) : Star t v := by
  induction h with
  | refl => exact k
  | next hs _ ih => exact .next hs (ih k)

def rep (c : Char) : Nat → List Char
  | 0 => []
  | n+1 => c::rep c n
theorem rep_add (c : Char) (n k : Nat) :
    rep c (n+k) = rep c n ++ rep c k := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [Nat.succ_add,rep,ih]
theorem rep_snoc (c : Char) (n : Nat) :
    rep c (n+1) = rep c n ++ [c] := by
  simpa [rep] using rep_add c n 1

def encL : List Nat → List Char
  | [] => ['#']
  | n::L => rep 'l' n ++ ['b'] ++ encL L
def encR : List Nat → List Char
  | [] => ['$']
  | n::R => rep 'r' n ++ ['c'] ++ encR R
def encode (t : Tokens) : UConfig :=
  ⟨match t.mode with | .A => 'A' | .E => 'E', encL t.l, encR t.r⟩

theorem transfer (k : Nat) (L R : List Char) :
    Star ⟨'X',rep 'l' k ++ ['b'] ++ L,R⟩
         ⟨'E',L,rep 'r' k ++ R⟩ := by
  induction k generalizing R with
  | zero =>
    simpa [rep] using one (⟨'X','E',['b'],[],[],[]⟩) (by decide) (L) (R)
  | succ k ih =>
    have h : Star ⟨'X',rep 'l' (k+1) ++ ['b'] ++ L,R⟩
        ⟨'X',rep 'l' k ++ ['b'] ++ L,'r'::R⟩ := by
      simpa [rep,List.append_assoc] using one (⟨'X','X',['l'],[],[],['r']⟩) (by decide) (rep 'l' k ++ ['b'] ++ L) (R)
    have h2 := ih ('r'::R)
    rw [rep_snoc 'r' k]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using join h h2

theorem step_pos {t u : Tokens} (h : Step t u) (hp : Pos t.l) : Pos u.l := by
  cases h with
  | a3 => exact posCons (by decide) hp
  | a11 => exact posCons (by decide) hp
  | a13 => exact posCons (by decide) (posCons (by decide) hp)
  | a12 L G => exact posBump L hp
  | a1large k L G => exact posBump L hp
  | a1end L => exact posBump L hp
  | a2 => exact hp
  | alarge => exact hp
  | aend => exact hp
  | a10 => exact hp
  | a10end => exact hp
  | e1 => exact posTail hp
  | e2 L G => exact posBump L (posTail hp)
  | eLarge => exact posTail hp
  | eEnd => exact posCons (by decide) posNil

/-- Every exact guarded token step is simulated by the finite unary rules.
No cap or bound on the natural-number tokens occurs. -/
theorem step_sim {t u : Tokens} (h : Step t u) (hp : Pos t.l) :
    Star (encode t) (encode u) := by
  cases h with
  | a3 L G hg =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',[],['r','r','r','c'],['l','l','l','b'],[]⟩) (by decide) (encL L) (encR G)
  | a11 L G hg =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',[],['r','c','r','c'],['l','l','l','b'],[]⟩) (by decide) (encL L) (encR G)
  | a13 L G hg =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',[],['r','c','r','r','r','c'],['l','b','l','l','l','b'],[]⟩) (by decide) (encL L) (encR G)
  | a12 L G =>
    cases L with
    | nil =>
      simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',['#'],['r','c','r','r','c'],['l','b','l','b','#'],['r','c']⟩) (by decide) ([]) (encR G)
    | cons n L =>
      have hn : 0<n := hp n (by simp)
      cases n with
      | zero => omega
      | succ n =>
        simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',['l'],['r','c','r','r','c'],['l','b','l','l'],['r','c']⟩) (by decide) (rep 'l' n ++ ['b'] ++ encL L) (encR G)
  | a1large k L G =>
    cases L with
    | nil =>
      simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',['#'],['r','c','r','r','r','r'],['l','b','l','b','#'],['r','r','r']⟩) (by decide) ([]) (rep 'r' k ++ ['c'] ++ encR G)
    | cons n L =>
      have hn : 0<n := hp n (by simp)
      cases n with
      | zero => omega
      | succ n =>
        simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',['l'],['r','c','r','r','r','r'],['l','b','l','l'],['r','r','r']⟩) (by decide) (rep 'l' n ++ ['b'] ++ encL L) (rep 'r' k ++ ['c'] ++ encR G)
  | a1end L =>
    cases L with
    | nil =>
      simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',['#'],['r','c','$'],['l','b','l','b','#'],['$']⟩) (by decide) ([]) ([])
    | cons n L =>
      have hn : 0<n := hp n (by simp)
      cases n with
      | zero => omega
      | succ n =>
        simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','A',['l'],['r','c','$'],['l','b','l','l'],['$']⟩) (by decide) (rep 'l' n ++ ['b'] ++ encL L) ([])
  | a2 L G =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','E',[],['r','r','c'],[],['r','c','c']⟩) (by decide) (encL L) (encR G)
  | alarge k L G =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','E',[],['r','r','r','r'],[],['r','c','r','r']⟩) (by decide) (encL L) (rep 'r' k ++ ['c'] ++ encR G)
  | aend L =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','E',[],['$'],[],['r','c','$']⟩) (by decide) (encL L) ([])
  | a10 k L G =>
    cases k with
    | zero =>
      simpa [encode,encL,encR,rep,List.append_assoc] using one (⟨'A','E',[],['r','c','c','c'],[],['r','r','r','c']⟩) (by decide) (encL L) (encR G)
    | succ k =>
      simpa [encode,encL,encR,rep,List.append_assoc] using one (⟨'A','E',[],['r','c','c','r'],[],['r','r','r','r']⟩) (by decide) (encL L) (rep 'r' k ++ ['c'] ++ encR G)
  | a10end L =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'A','E',[],['r','c','c','$'],[],['$']⟩) (by decide) (encL L) ([])
  | e1 L G hg =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'E','E',['l','b'],[],[],['r','c']⟩) (by decide) (encL L) (encR G)
  | e2 L G =>
    have ht := posTail hp
    cases L with
    | nil =>
      simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'E','A',['l','l','b','#'],[],['l','b','l','b','#'],[]⟩) (by decide) ([]) (encR G)
    | cons n L =>
      have hn : 0<n := ht n (by simp)
      cases n with
      | zero => omega
      | succ n =>
        simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'E','A',['l','l','b','l'],[],['l','b','l','l'],[]⟩) (by decide) (rep 'l' n ++ ['b'] ++ encL L) (encR G)
  | eLarge k L G hg =>
    have h1 : Star (encode ⟨.E,(k+3)::L,G⟩)
        ⟨'X',rep 'l' k ++ ['b'] ++ encL L,['r','r','r','c'] ++ encR G⟩ := by
      simpa [encode,encL,encR,rep,List.append_assoc] using one (⟨'E','X',['l','l','l'],[],[],['r','r','r','c']⟩) (by decide) (rep 'l' k ++ ['b'] ++ encL L) (encR G)
    have h2 := transfer k (encL L) (['r','r','r','c'] ++ encR G)
    apply join h1
    change Star ⟨'X',rep 'l' k ++ ['b'] ++ encL L,['r','r','r','c'] ++ encR G⟩
      ⟨'E',encL L,rep 'r' (k+3) ++ ['c'] ++ encR G⟩
    rw [rep_add 'r' k 3]
    simpa [rep,List.append_assoc] using h2
  | eEnd G =>
    simpa [encode,encL,encR,rep,bump,List.append_assoc] using one (⟨'E','A',['#'],[],['l','b','#'],[]⟩) (by decide) ([]) (encR G)

def Closed (I : UConfig → Prop) : Prop :=
  ∀ t ∈ rules, ∀ L R, I ⟨t.m,t.a++L,t.b++R⟩ → I ⟨t.n,t.c++L,t.d++R⟩
theorem star_closed {I : UConfig → Prop} (hc : Closed I)
    {t u : UConfig} (h : Star t u) (ht : I t) : I u := by
  induction h with
  | refl => exact ht
  | next hs _ ih =>
    apply ih
    cases hs with
    | apply t h L R => exact hc t h L R ht

/-- Any unary local-rule invariant excluding the two exact A-gateways
proves the original-machine nonhalting claim. -/
theorem unary_never (I : UConfig → Prop)
    (h0 : I (encode seed)) (hc : Closed I)
    (avoid : ∀ t, I (encode t) → ¬ Gate t)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply conditional_never (fun t => Pos t.l ∧ P t ∧ I (encode t))
  · exact ⟨posNil,initial,h0⟩
  · intro t h
    obtain ⟨u,hs⟩ := progress h.2.1
    exact ⟨u,⟨step_pos hs h.1,preserved h.2.1 (avoid t h.2.2) hs,
      star_closed hc (step_sim hs h.1) h.2.2⟩,hs⟩
  · exact hm

#print axioms step_sim
#print axioms unary_never
end BB6.Agent7D116A1Unary
