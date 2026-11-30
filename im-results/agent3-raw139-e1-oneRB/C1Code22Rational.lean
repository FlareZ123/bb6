import C1Code22Boundary
namespace BB6.Agent3C1Code22
open BB6.Agent3ExcursionCounter (ZConfig)

abbrev Symbol := Option Bool
def bits (xs : List Bool) : List Symbol := xs.map some
def word (l r : List Bool) : List Symbol := bits l.reverse ++ [none] ++ bits r

def repeatWord {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | k+1 => w ++ repeatWord w k

theorem repeatWord_append {α : Type} (w : List α) (k : Nat) :
    repeatWord w k ++ w = w ++ repeatWord w k := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord,List.append_assoc,ih]

theorem repeatWord_reverse {α : Type} (w : List α) (k : Nat) :
    (repeatWord w k).reverse = repeatWord w.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatWord,List.reverse_append,ih,repeatWord_append]

theorem bits_append (a b : List Bool) : bits (a++b) = bits a ++ bits b := by simp [bits]
theorem bits_repeat (w : List Bool) (k : Nat) :
    bits (repeatWord w k) = repeatWord (bits w) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatWord,bits_append,ih]

theorem map_repeat (w : List Bool) (k : Nat) :
    (repeatWord w k).map some = repeatWord (w.map some) k := bits_repeat w k

-- E is encoded as none, and tape symbols as some false/true.
def W (s : List Nat) : List Symbol := s.map (fun a => if a=2 then none else some (a=1))
structure Rule where
  anyLeft : Bool
  in0 : List Symbol
  out0 : List Symbol
  inLoop : List Symbol
  outLoop : List Symbol
  in1 : List Symbol
  out1 : List Symbol
  deriving DecidableEq

def fixed (a : Bool) (x y : List Nat) : Rule := ⟨a,W x,W y,[],[],[],[]⟩
def loop (a : Bool) (x y xl yl x1 y1 : List Nat) : Rule := ⟨a,W x,W y,W xl,W yl,W x1,W y1⟩
def Floop (a : Bool) (x y : List Nat) : Rule := loop a x y [1,1] [1,0] [2,1,0,1] [1,0,1]
def Cloop (a : Bool) (x y : List Nat) : Rule := loop a x y [1,1] [0,1] [2,0,0,0,1] [0,1,0,1]

def rules : List Rule := [
  fixed true [2,0,1] [1,0,2],
  fixed true [2,0,0,0,0] [1,2,1,0,1],
  fixed true [2,0,0,1,0] [1,1,2,0,1],
  fixed true [2,0,0,1,1] [2,1,0,1,0],
  fixed true [2,1,0,0] [2,1,0,1],
  fixed true [2,1,1,0] [1,2,0,1],
  fixed true [0,2,1,1,1] [2,0,0,1,0],
  fixed true [1,2,1,1,1] [2,1,0,1,0],
  fixed false [2,1,1,1] [2,0,0,1,0],
  Floop true [1,0] [2,1,1],
  Floop false [] [2,0,1],
  Floop true [0,1,0,1] [2,0,0,1,0],
  Floop true [1,1,0,1] [2,1,0,1,0],
  Floop false [1,0,1] [2,0,0,1,0],
  Cloop true [0,1,0] [2,0,0,1],
  Cloop true [1,1,0] [2,1,0,1],
  Cloop false [1,0] [2,0,0,1],
  Cloop true [1,0,1] [2,1,1,1],
  Cloop false [1] [2,0,1,1]]

def inputWord (a : Rule) (u v : List Bool) (k : Nat) : List Symbol :=
  bits u ++ a.in0 ++ repeatWord a.inLoop k ++ a.in1 ++ bits v
def outputWord (a : Rule) (u v : List Bool) (k : Nat) : List Symbol :=
  bits u ++ a.out0 ++ repeatWord a.outLoop k ++ a.out1 ++ bits v

def Rewrites (x y : List Symbol) : Prop :=
  ∃ a ∈ rules, ∃ u v : List Bool, ∃ k : Nat,
    (a.anyLeft = false → u=[]) ∧ x=inputWord a u v k ∧ y=outputWord a u v k

theorem rewrite_of_rule (a : Rule) (ha : a ∈ rules) (u v : List Bool) (k : Nat)
    (hu : a.anyLeft = false → u=[]) : Rewrites (inputWord a u v k) (outputWord a u v k) :=
  ⟨a,ha,u,v,k,hu,rfl,rfl⟩

theorem fixed_rewrite (a : Rule) (ha : a ∈ rules) (u v : List Bool)
    (hu : a.anyLeft = false → u=[]) (x y : List Symbol)
    (hx : x = inputWord a u v 0) (hy : y = outputWord a u v 0) : Rewrites x y :=
  ⟨a,ha,u,v,0,hu,hx,hy⟩

-- Two leading ones produce one pair on the right and preserve the sweep mode.
def pair (f : Bool) : List Bool := if f then [true,false] else [false,true]

theorem sweep_pairs (f : Bool) (k : Nat) (l r : List Bool) :
    (sweep f (repeatWord [true,true] k ++ l) r).config =
      (sweep f l (repeatWord (pair f) k ++ r)).config ∧
    (sweep f (repeatWord [true,true] k ++ l) r).hole =
      (sweep f l (repeatWord (pair f) k ++ r)).hole := by
  induction k generalizing r with
  | zero => simp [repeatWord]
  | succ k ih =>
    have h := ih (pair f ++ r)
    have ha : repeatWord (pair f) k ++ pair f ++ r = repeatWord (pair f) (k+1) ++ r := by
      rw [repeatWord,repeatWord_append]
    rw [← List.append_assoc,ha] at h
    cases f <;> simpa [repeatWord,List.append_assoc,pair,sweep,add] using h

inductive Base : List Bool → Prop where
  | nil : Base []
  | zero (l) : Base (false::true::l)
  | single : Base [true]
  | oneZero (l) : Base (true::false::true::l)

theorem split_pairs (l : List Bool) (h : Good l) :
    ∃ k v, l=repeatWord [true,true] k ++ v ∧ Good v ∧ Base v := by
  cases h with
  | nil => exact ⟨0,[],rfl,.nil,.nil⟩
  | zeroOne h => exact ⟨0,_,rfl,.zeroOne h,.zero _⟩
  | @one l h =>
    cases h with
    | nil => exact ⟨0,_,rfl,.one .nil,.single⟩
    | zeroOne h => exact ⟨0,_,rfl,.one (.zeroOne h),.oneZero _⟩
    | @one l h =>
      obtain ⟨k,v,he,hg,hb⟩ := split_pairs l h
      exact ⟨k+1,v,by simp [repeatWord,he],hg,hb⟩
termination_by l.length

set_option maxHeartbeats 0 in
theorem F_sweep_rewrite (l s : List Bool) (h : Good l)
    (hs : (sweep true l (true::false::true::s)).hole = false) :
    Rewrites (word l (true::false::true::s))
      (word (sweep true l (true::false::true::s)).config.left
            (sweep true l (true::false::true::s)).config.right) := by
  obtain ⟨k,v,rfl,_,hb⟩ := split_pairs l h
  have hp := sweep_pairs true k v (true::false::true::s)
  rw [hp.1]
  rw [hp.2] at hs
  cases hb with
  | nil =>
    refine ⟨Floop false [] [2,0,1],by decide,[],s,k,by simp,?_,?_⟩ <;>
      simp [word,inputWord,outputWord,Floop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,ret,cfg,bits,List.append_assoc]
  | zero l =>
    refine ⟨Floop true [1,0] [2,1,1],by decide,l.reverse,s,k,by simp [Floop,Cloop,loop],?_,?_⟩ <;>
      simp [word,inputWord,outputWord,Floop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,ret,cfg,bits,List.append_assoc]
  | single => simp [sweep,add,bad] at hs
  | oneZero l =>
    cases l with
    | nil =>
      refine ⟨Floop false [1,0,1] [2,0,0,1,0],by decide,[],s,k,by simp,?_,?_⟩ <;>
        simp [word,inputWord,outputWord,Floop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,add,ret,cfg,bits,List.append_assoc]
    | cons b l =>
      cases b with
      | false =>
        refine ⟨Floop true [0,1,0,1] [2,0,0,1,0],by decide,l.reverse,s,k,by simp [Floop,Cloop,loop],?_,?_⟩ <;>
          simp [word,inputWord,outputWord,Floop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,add,ret,cfg,bits,List.append_assoc]
      | true =>
        refine ⟨Floop true [1,1,0,1] [2,1,0,1,0],by decide,l.reverse,s,k,by simp [Floop,Cloop,loop],?_,?_⟩ <;>
          simp [word,inputWord,outputWord,Floop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,add,ret,cfg,bits,List.append_assoc]

set_option maxHeartbeats 0 in
theorem C_sweep_rewrite (l s : List Bool) (h : Good l)
    (hs : (sweep false l (false::true::false::true::s)).hole = false) :
    Rewrites (word l (false::false::false::true::s))
      (word (sweep false l (false::true::false::true::s)).config.left
            (sweep false l (false::true::false::true::s)).config.right) := by
  obtain ⟨k,v,rfl,_,hb⟩ := split_pairs l h
  have hp := sweep_pairs false k v (false::true::false::true::s)
  rw [hp.1]
  rw [hp.2] at hs
  cases hb with
  | nil => simp [sweep,bad] at hs
  | zero l =>
    cases l with
    | nil =>
      refine ⟨Cloop false [1,0] [2,0,0,1],by decide,[],s,k,by simp,?_,?_⟩ <;>
        simp [word,inputWord,outputWord,Cloop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,ret,cfg,bits,List.append_assoc]
    | cons b l =>
      cases b with
      | false =>
        refine ⟨Cloop true [0,1,0] [2,0,0,1],by decide,l.reverse,s,k,by simp [Floop,Cloop,loop],?_,?_⟩ <;>
          simp [word,inputWord,outputWord,Cloop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,ret,cfg,bits,List.append_assoc]
      | true =>
        refine ⟨Cloop true [1,1,0] [2,1,0,1],by decide,l.reverse,s,k,by simp [Floop,Cloop,loop],?_,?_⟩ <;>
          simp [word,inputWord,outputWord,Cloop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,ret,cfg,bits,List.append_assoc]
  | single =>
    refine ⟨Cloop false [1] [2,0,1,1],by decide,[],s,k,by simp,?_,?_⟩ <;>
      simp [word,inputWord,outputWord,Cloop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,add,ret,cfg,bits,List.append_assoc]
  | oneZero l =>
    refine ⟨Cloop true [1,0,1] [2,1,1,1],by decide,l.reverse,s,k,by simp [Floop,Cloop,loop],?_,?_⟩ <;>
      simp [word,inputWord,outputWord,Cloop,loop,W,bits_append,bits_repeat,repeatWord_reverse,map_repeat,pair,sweep,add,ret,cfg,bits,List.append_assoc]

set_option maxHeartbeats 0 in
theorem macro_rewrite {l : List Bool} (h : Good l) {r : List Bool} (c : Case r)
    (hs : (returnStep l c).hole = false) :
    Rewrites (word l r) (word (returnStep l c).config.left (returnStep l c).config.right) := by
  cases c with
  | a s =>
    refine fixed_rewrite (fixed true [2,0,1] [1,0,2]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
      simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | b s =>
    refine fixed_rewrite (fixed true [2,0,0,0,0] [1,2,1,0,1]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
      simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | c s =>
    refine fixed_rewrite (fixed true [2,0,0,1,0] [1,1,2,0,1]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
      simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | d s =>
    refine fixed_rewrite (fixed true [2,0,0,1,1] [2,1,0,1,0]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
      simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | e s =>
    refine fixed_rewrite (fixed true [2,1,0,0] [2,1,0,1]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
      simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | f s =>
    refine fixed_rewrite (fixed true [2,1,1,0] [1,2,0,1]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
      simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | g s =>
    cases l with
    | nil =>
      refine fixed_rewrite (fixed false [2,1,1,1] [2,0,0,1,0]) (by decide) [] s (by simp) _ _ ?_ ?_ <;>
        simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
    | cons b l =>
      cases b with
      | false =>
        refine fixed_rewrite (fixed true [0,2,1,1,1] [2,0,0,1,0]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
          simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
      | true =>
        refine fixed_rewrite (fixed true [1,2,1,1,1] [2,1,0,1,0]) (by decide) l.reverse s (by simp [fixed]) _ _ ?_ ?_ <;>
          simp [word,inputWord,outputWord,fixed,W,bits,repeatWord,returnStep,ret,cfg,List.append_assoc]
  | h s => exact F_sweep_rewrite l s h hs
  | i s => exact C_sweep_rewrite l s h hs

#print axioms macro_rewrite
end BB6.Agent3C1Code22
