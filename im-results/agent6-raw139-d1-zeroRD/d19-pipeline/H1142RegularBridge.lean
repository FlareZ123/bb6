import H1142Section

namespace BB6.Agent6H1142.Regular
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent6H1142

-- A physical finite tape word, written from left to right.
def plain (b : Bool) : Nat := if b then 1 else 0
def mark (q : Fin 6) (b : Bool) : Nat := 2+2*q.val+plain b
def word (z : Z0) : List Nat := z.l.tail.reverse.map plain ++ [mark z.q (z.l.headD false)] ++ z.r.map plain

def padWord (u : List Nat) (a b : Nat) : List Nat := List.replicate a 0 ++ u ++ List.replicate b 0

def PR (R : List Nat → List Nat → Prop) (s t : Z0) : Prop :=
  ∃ a b c d, R (padWord (word s) a b) (padWord (word t) c d)

def Stable (R : List Nat → List Nat → Prop) : Prop :=
  ∀ x y a b, R x y → R (padWord x a b) (padWord y a b)

def Comp (R S : List Nat → List Nat → Prop) (x z : List Nat) : Prop :=
  ∃ y, R x y ∧ S y z

theorem pad_pad (u : List Nat) (a b c d : Nat) :
    padWord (padWord u a b) c d = padWord u (c+a) (b+d) := by
  simp only [padWord, ← List.append_assoc, List.replicate_append_replicate]; simp [List.append_assoc]

theorem comp_stable {R S : List Nat → List Nat → Prop} (hR : Stable R) (hS : Stable S) : Stable (Comp R S) := by
  intro x z a b ⟨y,h1,h2⟩
  exact ⟨padWord y a b,hR _ _ _ _ h1,hS _ _ _ _ h2⟩

theorem PR_comp {R S : List Nat → List Nat → Prop} (hR : Stable R) (hS : Stable S)
    {s t u : Z0} (h1 : PR R s t) (h2 : PR S t u) : PR (Comp R S) s u := by
  obtain ⟨a,b,c,d,h⟩ := h1
  obtain ⟨e,f,g,j,k⟩ := h2
  have h' := hR _ _ e f h
  have k' := hS _ _ c d k
  rw [pad_pad,pad_pad] at h' k'
  exact ⟨e+a,b+f,c+g,j+d,padWord (word t) (e+c) (d+f),h',by simpa only [Nat.add_comm c e,Nat.add_comm f d] using k'⟩

-- Context consists solely of unmarked binary tape bits.
def Frame (x y : List Nat) (s t : List Nat) : Prop :=
  ∃ L R : List Bool, s = L.map plain ++ x ++ R.map plain ∧ t = L.map plain ++ y ++ R.map plain

theorem frame_stable (x y : List Nat) : Stable (Frame x y) := by
  intro s t a b ⟨L,R,hs,ht⟩
  refine ⟨List.replicate a false ++ L,R ++ List.replicate b false,?_,?_⟩
  · rw [hs]; simp [padWord,plain,List.map_append,List.append_assoc]
  · rw [ht]; simp [padWord,plain,List.map_append,List.append_assoc]

-- The local word rewrite is exact even at implicit blank boundaries.
-- This lemma gives a general way to realize a framed rewrite from source stacks.
theorem word_cons (q : Fin 6) (b : Bool) (l r : List Bool) :
    word (cfg q (b::l) r) = l.reverse.map plain ++ [mark q b] ++ r.map plain := rfl

theorem pad_word_nil (q : Fin 6) (r : List Bool) : word (cfg q [] r) = word (cfg q [false] r) := rfl

-- Explicitly extend the strict left and right words with zero padding.
theorem word_pad (q : Fin 6) (b : Bool) (l r : List Bool) (a d : Nat) :
    word (cfg q (b :: (l ++ List.replicate a false)) (r ++ List.replicate d false)) = padWord (word (cfg q (b::l) r)) a d := by
  simp [word, padWord, List.reverse_append,List.map_append,plain,List.append_assoc]

-- Each stage uses a finite union of framed word patterns. Repetition
-- counts are unrestricted natural numbers.
def Framed (P : List Nat → List Nat → Prop) (u v : List Nat) : Prop :=
  ∃ x y, P x y ∧ Frame x y u v

theorem framed_stable (P : List Nat → List Nat → Prop) : Stable (Framed P) := by
  intro u v a b ⟨x,y,h,f⟩
  exact ⟨x,y,h,frame_stable x y u v a b f⟩

def CstepP (x y : List Nat) : Prop := ∃ b : Bool, x = [plain b,6] ∧ y = [mark 3 b,1]
def DsweepP (x y : List Nat) : Prop :=
  (∃ b : Bool, x = [8,plain b] ∧ y = [1,mark 4 b]) ∨
  (∃ (n : Nat) (b : Bool), x = [9] ++ List.replicate n 1 ++ [0,plain b] ∧
    y = [0] ++ List.replicate n 0 ++ [1,mark 4 b])

def Cstep := Framed CstepP
def Dsweep := Framed DsweepP

theorem Cstep_source (l r : List Bool) :
    PR Cstep (cfg 2 (false::l) r) (cfg 3 l (true::r)) := by
  cases l with
  | nil =>
    exact ⟨1,0,0,0,[0,6],[8,1],⟨false,rfl,rfl⟩,[],r,by simp [padWord,word,mark,plain] <;> decide,by simp [padWord,word,mark,plain] <;> decide⟩
  | cons b l =>
    exact ⟨0,0,0,0,[plain b,6],[mark 3 b,1],⟨b,rfl,rfl⟩,l.reverse,r,by simp [padWord,word,mark,plain,List.append_assoc] <;> decide,by simp [padWord,word,plain,List.append_assoc]⟩

theorem ones_split (r : List Bool) : ∃ n t, r = List.replicate n true ++ t ∧ t.headD false = false := by
  induction r with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | cons b r ih =>
    cases b
    · exact ⟨0,false::r,rfl,rfl⟩
    · obtain ⟨n,t,h,g⟩ := ih
      exact ⟨n+1,t,by rw [h]; rfl,g⟩

theorem d_prefix (n : Nat) (L t : List Bool) :
    (dScan (true::L) (List.replicate n true ++ t)).z =
      (dScan (true::(List.replicate n false ++ L)) t).z := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,dScan,tick,List.headD_cons,List.tail_cons,ite_true]
    rw [ih (false::L)]
    have h : List.replicate n false ++ false::L = false::(List.replicate n false ++ L) := by
      calc
        _ = (List.replicate n false ++ [false]) ++ L := by simp
        _ = List.replicate (n+1) false ++ L := by rw [show [false] = List.replicate 1 false from rfl, List.replicate_append_replicate]
        _ = _ := rfl
    rw [h]

theorem rep_cons {α : Type} (n : Nat) (b : α) (L : List α) :
    List.replicate n b ++ b::L = b::(List.replicate n b ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem Dstage_source (l r : List Bool) : ∃ e : Z0,
    PR Dsweep (cfg 3 l r) e ∧ e.q = 4 ∧ (dScan l r).z = (eScan e.l e.r).z := by
  cases l with
  | nil =>
    cases r with
    | nil => exact ⟨cfg 4 [false,true] [],⟨0,1,0,0,[8,0],[1,10],Or.inl ⟨false,rfl,rfl⟩,[],[],rfl,rfl⟩,rfl,rfl⟩
    | cons b r => exact ⟨cfg 4 [b,true] r,⟨0,0,0,0,[8,plain b],[1,mark 4 b],Or.inl ⟨b,rfl,rfl⟩,[],r,by simp [word,padWord,mark,plain] <;> decide,by simp [word,padWord,plain]⟩,rfl,rfl⟩
  | cons h L =>
    cases h with
    | false =>
      cases r with
      | nil => exact ⟨cfg 4 (false::true::L) [],⟨0,1,0,0,[8,0],[1,10],Or.inl ⟨false,rfl,rfl⟩,L.reverse,[],by simp [padWord,word,mark,plain,List.append_assoc] <;> decide,by simp [padWord,word,mark,plain,List.append_assoc] <;> decide⟩,rfl,rfl⟩
      | cons b r => exact ⟨cfg 4 (b::true::L) r,⟨0,0,0,0,[8,plain b],[1,mark 4 b],Or.inl ⟨b,rfl,rfl⟩,L.reverse,r,by simp [padWord,word,mark,plain,List.append_assoc] <;> decide,by simp [padWord,word,plain,List.append_assoc]⟩,rfl,rfl⟩
    | true =>
      obtain ⟨n,t,hr,ht⟩ := ones_split r
      subst r
      rw [d_prefix]
      let L' := List.replicate n false ++ L
      cases t with
      | nil =>
        refine ⟨cfg 4 (false::true::false::L') [],⟨0,2,0,0,[9] ++ List.replicate n 1 ++ [0,0],[0] ++ List.replicate n 0 ++ [1,10],Or.inr ⟨n,false,rfl,rfl⟩,L.reverse,[],?_,?_⟩,rfl,rfl⟩
        · simp [padWord,word,mark,plain,List.append_assoc] <;> decide
        · simp [L',padWord,word,mark,plain,List.reverse_append,List.map_append,List.append_assoc,rep_cons] <;> decide
      | cons a t =>
        have ha : a = false := ht
        subst a
        cases t with
        | nil =>
          refine ⟨cfg 4 (false::true::false::L') [],⟨0,1,0,0,[9] ++ List.replicate n 1 ++ [0,0],[0] ++ List.replicate n 0 ++ [1,10],Or.inr ⟨n,false,rfl,rfl⟩,L.reverse,[],?_,?_⟩,rfl,rfl⟩
          · simp [padWord,word,mark,plain,List.append_assoc] <;> decide
          · simp [L',padWord,word,mark,plain,List.reverse_append,List.map_append,List.append_assoc,rep_cons] <;> decide
        | cons b R =>
          refine ⟨cfg 4 (b::true::false::L') R,⟨0,0,0,0,[9] ++ List.replicate n 1 ++ [0,plain b],[0] ++ List.replicate n 0 ++ [1,mark 4 b],Or.inr ⟨n,b,rfl,rfl⟩,L.reverse,R,?_,?_⟩,rfl,rfl⟩
          · simp [padWord,word,mark,plain,List.append_assoc] <;> decide
          · simp [L',padWord,word,plain,List.reverse_append,List.map_append,List.append_assoc,rep_cons]

def blocks {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n+1 => w ++ blocks w n

theorem blocks_snoc {α : Type} (w : List α) (n : Nat) :
    blocks w n ++ w = w ++ blocks w n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => simp only [blocks,List.append_assoc,ih]

theorem blocks_rev {α : Type} (w : List α) (n : Nat) :
    (blocks w n).reverse = blocks w.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blocks,List.reverse_append,ih,blocks_snoc]

theorem blocks_map {α β : Type} (f : α → β) (w : List α) (n : Nat) :
    (blocks w n).map f = blocks (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blocks,List.map_append,ih]

def EloopP (x y : List Nat) : Prop :=
  (∃ b : Bool, x = [mark 4 b] ∧ y = x) ∨
  (∃ (n : Nat) (b : Bool), x = [plain b] ++ blocks [1,0] n ++ [1,10] ∧
    y = [mark 4 b] ++ blocks [0,1] n ++ [0,1])
def EexitP (x y : List Nat) : Prop :=
  (∃ b : Bool, x = [11,plain b] ∧ y = [0,mark 0 b]) ∨ (x = [0,10] ∧ y = [1,7])
def Eloop := Framed EloopP
def Eexit := Framed EexitP

def EStop (l : List Bool) : Prop := ¬ ∃ L, l = false::true::L

theorem epair_split (l : List Bool) : ∃ n t, l = blocks [false,true] n ++ t ∧ EStop t := by
  cases l with
  | nil => exact ⟨0,[],rfl,by simp [EStop]⟩
  | cons a l =>
    cases l with
    | nil => exact ⟨0,[a],rfl,by simp [EStop]⟩
    | cons b l =>
      by_cases h : a = false ∧ b = true
      · obtain ⟨ha,hb⟩ := h; subst a; subst b
        obtain ⟨n,t,h,g⟩ := epair_split l
        exact ⟨n+1,t,by rw [h]; rfl,g⟩
      · exact ⟨0,a::b::l,rfl,by simpa [EStop] using h⟩
termination_by l.length

theorem e_prefix (n : Nat) (t r : List Bool) :
    (eScan (blocks [false,true] n ++ t) r).z =
      (eScan t (blocks [false,true] n ++ r)).z := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change (eScan (blocks [false,true] n ++ t) (false::true::r)).z = _
    rw [ih]
    rw [show blocks [false,true] n ++ false::true::r = blocks [false,true] (n+1) ++ r by
      change blocks [false,true] n ++ ([false,true] ++ r) = ([false,true] ++ blocks [false,true] n) ++ r
      rw [← List.append_assoc,blocks_snoc]]

theorem Eloop_source (n : Nat) (t r : List Bool) :
    PR Eloop (cfg 4 (blocks [false,true] n ++ t) r) (cfg 4 t (blocks [false,true] n ++ r)) := by
  cases n with
  | zero =>
    exact ⟨0,0,0,0,[mark 4 (t.headD false)],[mark 4 (t.headD false)],Or.inl ⟨_,rfl,rfl⟩,t.tail.reverse,r,by simp [blocks,padWord,word],by simp [blocks,padWord,word]⟩
  | succ n =>
    cases t with
    | nil =>
      refine ⟨1,0,0,0,[0] ++ blocks [1,0] n ++ [1,10],[10] ++ blocks [0,1] n ++ [0,1],Or.inr ⟨n,false,rfl,rfl⟩,[],r,?_,?_⟩
      · simp [blocks,padWord,word,mark,plain,List.reverse_append,List.map_append,blocks_rev,blocks_map,List.append_assoc] <;> decide
      · simp [blocks,padWord,word,mark,plain,List.map_append,blocks_map,List.append_assoc]
        constructor
        · decide
        · change [0,1] ++ (blocks [0,1] n ++ r.map plain) = blocks [0,1] n ++ ([0,1] ++ r.map plain)
          rw [← List.append_assoc,← List.append_assoc,blocks_snoc]
    | cons b T =>
      refine ⟨0,0,0,0,[plain b] ++ blocks [1,0] n ++ [1,10],[mark 4 b] ++ blocks [0,1] n ++ [0,1],Or.inr ⟨n,b,rfl,rfl⟩,T.reverse,r,?_,?_⟩
      · simp [blocks,padWord,word,mark,plain,List.reverse_append,List.map_append,blocks_rev,blocks_map,List.append_assoc] <;> decide
      · simp [blocks,padWord,word,plain,List.map_append,blocks_map,List.append_assoc]
        change [0,1] ++ (blocks [0,1] n ++ r.map plain) = blocks [0,1] n ++ ([0,1] ++ r.map plain)
        rw [← List.append_assoc,← List.append_assoc,blocks_snoc]

def afterE (z : Z0) : Exit :=
  if z.q = 0 then aScan (z.l.headD false) z.l.tail z.r else cFinish z.l z.r

theorem Eexit_source (l r : List Bool) (hs : EStop l) : ∃ t : Z0,
    PR Eexit (cfg 4 l r) t ∧ (t.q = 0 ∨ t.q = 2) ∧ (eScan l r).z = (afterE t).z := by
  cases l with
  | nil =>
    exact ⟨cfg 2 [true,true] r,⟨1,0,0,0,[0,10],[1,7],Or.inr ⟨rfl,rfl⟩,[],r,by simp [word,padWord,mark,plain] <;> decide,by simp [word,padWord,mark,plain] <;> decide⟩,Or.inr rfl,rfl⟩
  | cons b l =>
    cases b with
    | true =>
      cases r with
      | nil =>
        refine ⟨cfg 0 (false::false::l) [],⟨0,1,0,0,[11,0],[0,2],Or.inl ⟨false,rfl,rfl⟩,l.reverse,[],?_,?_⟩,Or.inl rfl,rfl⟩
        · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
        · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
      | cons b r =>
        refine ⟨cfg 0 (b::false::l) r,⟨0,0,0,0,[11,plain b],[0,mark 0 b],Or.inl ⟨b,rfl,rfl⟩,l.reverse,r,?_,?_⟩,Or.inl rfl,rfl⟩
        · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
        · simp [word,padWord,plain,List.append_assoc]
    | false =>
      cases l with
      | nil =>
        exact ⟨cfg 2 [true,true] r,⟨1,0,0,0,[0,10],[1,7],Or.inr ⟨rfl,rfl⟩,[],r,by simp [word,padWord,mark,plain] <;> decide,by simp [word,padWord,mark,plain] <;> decide⟩,Or.inr rfl,rfl⟩
      | cons c L =>
        cases c with
        | true => exact False.elim (hs ⟨L,rfl⟩)
        | false =>
          refine ⟨cfg 2 (true::true::L) r,⟨0,0,0,0,[0,10],[1,7],Or.inr ⟨rfl,rfl⟩,L.reverse,r,?_,?_⟩,Or.inr rfl,rfl⟩
          · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
          · simp [word,padWord,mark,plain,List.append_assoc] <;> decide

theorem Estage_source (l r : List Bool) : ∃ t : Z0,
    PR (Comp Eloop Eexit) (cfg 4 l r) t ∧ (t.q = 0 ∨ t.q = 2) ∧ (eScan l r).z = (afterE t).z := by
  obtain ⟨n,t,hl,hs⟩ := epair_split l
  subst l
  rw [e_prefix]
  obtain ⟨u,h,hu,he⟩ := Eexit_source t (blocks [false,true] n ++ r) hs
  exact ⟨u,PR_comp (framed_stable _) (framed_stable _) (Eloop_source n t r) h,hu,he⟩

def AloopP (x y : List Nat) : Prop :=
  (∃ (q : Fin 6) (b : Bool), (q = 0 ∨ q = 2) ∧ x = [mark q b] ∧ y = x) ∨
  (∃ n : Nat, x = [2] ++ List.replicate (n+1) 1 ∧ y = List.replicate (n+1) 0 ++ [2])
def AexitP (x y : List Nat) : Prop :=
  (∃ b : Bool, x = [mark 2 b] ∧ y = x) ∨
  (∃ b : Bool, x = [2,0,plain b] ∧ y = [1,1,mark 2 b]) ∨
  (∃ b : Bool, x = [3,0,plain b] ∧ y = [0,1,mark 2 b]) ∨
  (x = [3,1] ∧ y = [0,13])
def Aloop := Framed AloopP
def Aexit := Framed AexitP

theorem a_prefix (n : Nat) (L t : List Bool) :
    (aZero L (List.replicate n true ++ t)).z =
      (aZero (List.replicate n false ++ L) t).z := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    change (aZero (false::L) (List.replicate n true ++ t)).z = _
    rw [ih,rep_cons]
    rfl

theorem Aloop_source (n : Nat) (L t : List Bool) :
    PR Aloop (cfg 0 (false::L) (List.replicate n true ++ t))
      (cfg 0 (false::(List.replicate n false ++ L)) t) := by
  cases n with
  | zero =>
    refine ⟨0,0,0,0,[2],[2],Or.inl ⟨0,false,Or.inl rfl,rfl,rfl⟩,L.reverse,t,?_,?_⟩ <;>
      simp [word,padWord,mark,plain] <;> decide
  | succ n =>
    refine ⟨0,0,0,0,[2] ++ List.replicate (n+1) 1,List.replicate (n+1) 0 ++ [2],Or.inr ⟨n,rfl,rfl⟩,L.reverse,t,?_,?_⟩
    · simp [word,padWord,mark,plain,List.map_append,List.append_assoc] <;> decide
    · simp [word,padWord,mark,plain,List.reverse_append,List.map_append,List.append_assoc] <;> decide

def afterA (z : Z0) : Exit := if z.q = 5 then ⟨0,z⟩ else cFinish z.l z.r

theorem Aexit_zero (L t : List Bool) (ht : t.headD false = false) : ∃ u : Z0,
    PR Aexit (cfg 0 (false::L) t) u ∧ u.q = 2 ∧ (aZero L t).z = (afterA u).z := by
  cases t with
  | nil =>
    refine ⟨cfg 2 (false::true::true::L) [],⟨0,2,0,0,[2,0,0],[1,1,6],Or.inr (Or.inl ⟨false,rfl,rfl⟩),L.reverse,[],?_,?_⟩,rfl,rfl⟩
    · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
    · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
  | cons b t =>
    have hb : b = false := ht
    subst b
    cases t with
    | nil =>
      refine ⟨cfg 2 (false::true::true::L) [],⟨0,1,0,0,[2,0,0],[1,1,6],Or.inr (Or.inl ⟨false,rfl,rfl⟩),L.reverse,[],?_,?_⟩,rfl,rfl⟩
      · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
      · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
    | cons b R =>
      refine ⟨cfg 2 (b::true::true::L) R,⟨0,0,0,0,[2,0,plain b],[1,1,mark 2 b],Or.inr (Or.inl ⟨b,rfl,rfl⟩),L.reverse,R,?_,?_⟩,rfl,rfl⟩
      · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
      · simp [word,padWord,plain,List.append_assoc]

theorem Aexit_one (L r : List Bool) : ∃ u : Z0,
    PR Aexit (cfg 0 (true::L) r) u ∧ (u.q = 2 ∨ queryPoint u) ∧ (aScan true L r).z = (afterA u).z := by
  cases r with
  | nil =>
    refine ⟨cfg 2 (false::true::false::L) [],⟨0,2,0,0,[3,0,0],[0,1,6],Or.inr (Or.inr (Or.inl ⟨false,rfl,rfl⟩)),L.reverse,[],?_,?_⟩,Or.inl rfl,rfl⟩
    · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
    · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
  | cons b r =>
    cases b with
    | true =>
      refine ⟨cfg 5 (true::false::L) r,⟨0,0,0,0,[3,1],[0,13],Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),L.reverse,r,?_,?_⟩,Or.inr ⟨rfl,rfl⟩,rfl⟩
      · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
      · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
    | false =>
      cases r with
      | nil =>
        refine ⟨cfg 2 (false::true::false::L) [],⟨0,1,0,0,[3,0,0],[0,1,6],Or.inr (Or.inr (Or.inl ⟨false,rfl,rfl⟩)),L.reverse,[],?_,?_⟩,Or.inl rfl,rfl⟩
        · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
        · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
      | cons b R =>
        refine ⟨cfg 2 (b::true::false::L) R,⟨0,0,0,0,[3,0,plain b],[0,1,mark 2 b],Or.inr (Or.inr (Or.inl ⟨b,rfl,rfl⟩)),L.reverse,R,?_,?_⟩,Or.inl rfl,rfl⟩
        · simp [word,padWord,mark,plain,List.append_assoc] <;> decide
        · simp [word,padWord,plain,List.append_assoc]

theorem PR_same {P : List Nat → List Nat → Prop} (z : Z0)
    (h : P [mark z.q (z.l.headD false)] [mark z.q (z.l.headD false)]) : PR (Framed P) z z := by
  exact ⟨0,0,0,0,_,_,h,z.l.tail.reverse,z.r,by simp [word,padWord],by simp [word,padWord]⟩

theorem Astage_source (z : Z0) (hz : z.q = 0 ∨ z.q = 2) : ∃ u : Z0,
    PR (Comp Aloop Aexit) z u ∧ (u.q = 2 ∨ queryPoint u) ∧ (afterE z).z = (afterA u).z := by
  rcases z with ⟨q,l,r⟩
  rcases hz with h|h
  · change q = 0 at h; subst q
    let L := l.tail
    let b := l.headD false
    have hw : word (cfg 0 l r) = word (cfg 0 (b::L) r) := rfl
    have hafter : (afterE (cfg 0 l r)).z = (aScan b L r).z := rfl
    rw [hafter]
    suffices ∃ u : Z0, PR (Comp Aloop Aexit) (cfg 0 (b::L) r) u ∧ (u.q = 2 ∨ queryPoint u) ∧ (aScan b L r).z = (afterA u).z by
      simpa only [PR,hw] using this
    cases hb : b with
    | false =>
      obtain ⟨n,t,hr,ht⟩ := ones_split r
      rw [hr]
      change ∃ u : Z0, PR (Comp Aloop Aexit) (cfg 0 (false::L) (List.replicate n true ++ t)) u ∧ (u.q = 2 ∨ queryPoint u) ∧ (aZero L (List.replicate n true ++ t)).z = (afterA u).z
      rw [a_prefix]
      obtain ⟨u,hu,hq,he⟩ := Aexit_zero (List.replicate n false ++ L) t ht
      exact ⟨u,PR_comp (framed_stable _) (framed_stable _) (Aloop_source n L t) hu,Or.inl hq,he⟩
    | true =>
      obtain ⟨u,hu,hq,he⟩ := Aexit_one L r
      exact ⟨u,PR_comp (framed_stable _) (framed_stable _) (PR_same _ (Or.inl ⟨0,true,Or.inl rfl,rfl,rfl⟩)) hu,hq,he⟩
  · change q = 2 at h; subst q
    refine ⟨cfg 2 l r,PR_comp (framed_stable _) (framed_stable _) (PR_same _ (Or.inl ⟨2,l.headD false,Or.inr rfl,rfl,rfl⟩)) (PR_same _ (Or.inl ⟨l.headD false,rfl,rfl⟩)),Or.inl rfl,rfl⟩

def CfinishP (x y : List Nat) : Prop :=
  (x = [6] ∧ y = x) ∨ (x = [13] ∧ y = x) ∨
  (∃ n : Nat, x = [0] ++ List.replicate n 1 ++ [7] ∧ y = [6] ++ List.replicate n 0 ++ [0])
def Cfinish := Framed CfinishP

theorem c_prefix (n : Nat) (t r : List Bool) :
    (cFinish (List.replicate n true ++ t) r).z =
      (cFinish t (List.replicate n false ++ r)).z := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change (cFinish (List.replicate n true ++ t) (false::r)).z = _
    rw [ih,rep_cons]
    rfl

theorem Cfinish_source (l r : List Bool) : PR Cfinish (cfg 2 l r) (cFinish l r).z := by
  obtain ⟨n,t,hl,ht⟩ := ones_split l
  subst l
  rw [c_prefix]
  cases n with
  | zero =>
    cases t with
    | nil => exact ⟨0,0,0,0,[6],[6],Or.inl ⟨rfl,rfl⟩,[],r,by simp [word,padWord,mark,plain] <;> decide,by simp [word,padWord,mark,plain,cFinish] <;> decide⟩
    | cons b L =>
      have hb : b = false := ht
      subst b
      exact ⟨0,0,0,0,[6],[6],Or.inl ⟨rfl,rfl⟩,L.reverse,r,by simp [word,padWord,mark,plain] <;> decide,by simp [word,padWord,mark,plain,cFinish] <;> decide⟩
  | succ n =>
    cases t with
    | nil =>
      refine ⟨1,0,0,0,[0] ++ List.replicate n 1 ++ [7],[6] ++ List.replicate n 0 ++ [0],Or.inr (Or.inr ⟨n,rfl,rfl⟩),[],r,?_,?_⟩
      · simp [word,padWord,mark,plain,List.replicate_succ,List.map_append,List.append_assoc] <;> decide
      · simp [word,padWord,mark,plain,cFinish,List.replicate_succ,List.map_append,List.append_assoc,rep_cons] <;> decide
    | cons b L =>
      have hb : b = false := ht
      subst b
      refine ⟨0,0,0,0,[0] ++ List.replicate n 1 ++ [7],[6] ++ List.replicate n 0 ++ [0],Or.inr (Or.inr ⟨n,rfl,rfl⟩),L.reverse,r,?_,?_⟩
      · simp [word,padWord,mark,plain,List.replicate_succ,List.reverse_append,List.map_append,List.append_assoc,rep_cons] <;> decide
      · simp [word,padWord,mark,plain,cFinish,List.replicate_succ,List.map_append,List.append_assoc,rep_cons] <;> decide

theorem final_stage (z : Z0) (h : z.q = 2 ∨ queryPoint z) : PR Cfinish z (afterA z).z := by
  rcases h with h|h
  · rcases z with ⟨q,l,r⟩
    change q=2 at h; subst q
    exact Cfinish_source l r
  · obtain ⟨hq,hb⟩ := h
    have hsame : (afterA z).z = z := by simp [afterA,hq]
    rw [hsame]
    apply PR_same
    exact Or.inr (Or.inl ⟨by rw [hq,hb]; decide,rfl⟩)

def SectionRel := Comp Cstep (Comp Dsweep (Comp (Comp Eloop Eexit) (Comp (Comp Aloop Aexit) Cfinish)))

theorem section_regular (z : Z0) (hz : sectionPoint z) : PR SectionRel z (nextSection z).z := by
  rcases z with ⟨q,l,r⟩
  rcases hz with ⟨hq,hb⟩
  change q=2 at hq; subst q
  let L := l.tail
  have hw : word (cfg 2 l r) = word (cfg 2 (false::L) r) := by
    change l.headD false = false at hb
    simp only [word,L,List.tail_cons,List.headD_cons,hb]
  have hn : (nextSection (cfg 2 l r)).z = (dScan L (true::r)).z := rfl
  rw [hn]
  suffices PR SectionRel (cfg 2 (false::L) r) (dScan L (true::r)).z by
    simpa only [PR,hw] using this
  obtain ⟨e,he,heq,hd⟩ := Dstage_source L (true::r)
  obtain ⟨a,ha,haq,hE⟩ := Estage_source e.l e.r
  have he' : PR (Comp Eloop Eexit) e a := by
    rcases e with ⟨q,l,r⟩; change q=4 at heq; subst q; exact ha
  obtain ⟨u,hu,huq,hA⟩ := Astage_source a haq
  rw [hd,hE,hA]
  have hf := final_stage u huq
  exact PR_comp (framed_stable _) (comp_stable (framed_stable _) (comp_stable (comp_stable (framed_stable _) (framed_stable _)) (comp_stable (comp_stable (framed_stable _) (framed_stable _)) (framed_stable _)))) (Cstep_source L r)
    (PR_comp (framed_stable _) (comp_stable (comp_stable (framed_stable _) (framed_stable _)) (comp_stable (comp_stable (framed_stable _) (framed_stable _)) (framed_stable _))) he
      (PR_comp (comp_stable (framed_stable _) (framed_stable _)) (comp_stable (comp_stable (framed_stable _) (framed_stable _)) (framed_stable _)) he'
        (PR_comp (comp_stable (framed_stable _) (framed_stable _)) (framed_stable _) hu hf)))

/-- A zero-padding invariant language closed under the exact section relation
    suffices for nonhalting of every compatible completion of H1142. -/
theorem never_of_regular_invariant (L : List Nat → Prop)
    (pad : ∀ w a b, L (padWord w a b) ↔ L w)
    (initial : L (word seed))
    (safe : ∀ z, L (word z) → sectionPoint z)
    (closed : ∀ x y, L x → SectionRel x y → L y)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_sections _ m hm
  have inv : ∀ n, L (word (orbit n)) := by
    intro n
    induction n with
    | zero => exact initial
    | succ n ih =>
      obtain ⟨a,b,c,d,h⟩ := section_regular (orbit n) (safe _ ih)
      exact (pad _ c d).mp (closed _ _ ((pad _ a b).mpr ih) h)
  exact fun n => safe _ (inv n)

#print axioms section_regular
#print axioms never_of_regular_invariant
end BB6.Agent6H1142.Regular
