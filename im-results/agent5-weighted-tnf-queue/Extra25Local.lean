import SweepPumping
import PhaseTree
import H081Padding

namespace BB6.Agent5Extra25
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6Coverage.Agent47H081 (WordEq ZEq word_refl word_symm word_trans word_cons word_append_zeros zeq_refl zeq_symm zeq_trans run0_eq)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The two exact literals differ at E0 only. -/
def p (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨false,false,0⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,if v then 3 else 2⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def O (n : Nat) : List Bool := rep [true] n
def T : List Bool := [true,true,true]
def W : List Bool := [true,true,false]
def U : List Bool := [false,true]
def bit (s : Bool) : Nat := if s then 1 else 0
def flag (s : Bool) (R : List Bool) : List Bool := if s then true::R else R
/-- Include a terminal blank so every token tail has an explicit first zero. -/
def enc : List Bool → List Bool
  | [] => [false]
  | s::B => false::flag s (enc B)
/-- L excludes the current cell and is nearest-first; R includes it. -/
def atD (L R : List Bool) : Z0 := ⟨3,R.headD false::L,R.tail⟩
def D (L : List Bool) (n : Nat) (B : List Bool) : Z0 :=
  atD (false::L) (O n ++ false::enc B)

def Reach (v : Bool) (a b : Z0) : Prop := ∃ n z, 0<n ∧ run0 (p v) n a = some z ∧ ZEq z b

theorem exactReach {v n a b} (hn : 0<n) (h : run0 (p v) n a = some b) : Reach v a b :=
  ⟨n,b,hn,h,zeq_refl _⟩

theorem trans {v a b c} (h : Reach v a b) (g : Reach v b c) : Reach v a c := by
  obtain ⟨n,t,hn,ht,he⟩ := h
  obtain ⟨m,u,hm,hu,he'⟩ := g
  obtain ⟨z,hz,hze⟩ := run0_eq (p v) m (zeq_symm he) hu
  exact ⟨n+m,z,by omega,join0 ht hz,zeq_trans (zeq_symm hze) he'⟩

theorem adjust {v a b a' b'} (ha : ZEq a a') (hb : ZEq b b') (h : Reach v a b) : Reach v a' b' := by
  obtain ⟨n,z,hn,hz,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := run0_eq (p v) n ha hz
  exact ⟨n,u,hn,hu,zeq_trans (zeq_symm hu') (zeq_trans he hb)⟩

theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

theorem O_add (a b : Nat) : O (a+b) = O a ++ O b := rep_add _ _ _
theorem O_succ (n : Nat) : O (n+1) = true::O n := rfl

theorem triples (k : Nat) : O (3*k) = rep T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,O_add,ih] <;> rfl

theorem dBlock (v : Bool) (L R : List Bool) :
    run0 (p v) 3 (atD L (T++R)) = some (atD (W++L) R) := by
  rfl

theorem dSweep (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (p v) (3*k) (atD L (rep T k++R)) = some (atD (rep W k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 := dBlock v L (rep T k++R)
    have h2 := ih (W++L)
    have h3 := join0 h1 h2
    have e : rep W k ++ (W++L) = rep W (k+1) ++ L := by
      rw [← List.append_assoc,rep_snoc,rep]
    rw [e] at h3
    rw [show 3*(k+1)=3+3*k by omega]
    simpa only [rep,List.append_assoc] using h3

theorem turn (v s : Bool) (X R : List Bool) :
    run0 (p v) (1+2*bit s) (atD (true::true::false::X) (O (bit s)++false::R)) =
      some ⟨0,true::true::false::X,false::flag s R⟩ := by
  cases v <;> cases s <;> rfl

theorem eight (v : Bool) (X R : List Bool) :
    run0 (p v) 8 ⟨0,true::true::false::X,false::R⟩ =
      some ⟨0,true::true::true::X,false::R⟩ := by rfl

/-- Erase the current one, sweep over n+1 ones to the left, turn and
    erase the first one. The final D run has length n. -/
theorem carry (v : Bool) (n : Nat) (P R : List Bool) :
    run0 (p v) (n+4) ⟨0,true::(O (n+1)++false::P),R⟩ =
      some (atD (false::true::P) (O n++false::R)) := by
  have h1 : run0 (p v) 1 ⟨0,true::(O (n+1)++false::P),R⟩ =
      some ⟨1,O (n+1)++false::P,false::R⟩ := by rfl
  have h2 := sweepL (p v) 1 [] [] [true] [true] 1 (by intro l r; rfl) (n+1) (false::P) (false::R)
  have h2' : run0 (p v) (n+1) ⟨1,O (n+1)++false::P,false::R⟩ =
      some ⟨1,false::P,O (n+1)++false::R⟩ := by simpa [O] using h2
  have h3 : run0 (p v) 2 ⟨1,false::P,O (n+1)++false::R⟩ =
      some (atD (false::true::P) (O n++false::R)) := by rfl
  have H := join0 (join0 h1 h2') h3
  rw [show 1+(n+1)+2=n+4 by omega] at H
  exact H

theorem push_one (v s : Bool) (L B : List Bool) :
    Reach v (D L (3+bit s) B) (D (true::L) 1 (s::B)) := by
  have h1 := dSweep v 1 (false::L) (O (bit s)++false::enc B)
  have h2 := turn v s (false::L) (enc B)
  have h3 := eight v (false::L) (flag s (enc B))
  have h4 := carry v 1 L (false::flag s (enc B))
  have H := join0 (join0 (join0 h1 h2) h3) h4
  apply exactReach (by omega : 0 < 3*1+(1+2*bit s)+8+(1+4))
  unfold D
  rw [O_add,triples]
  simpa only [List.append_assoc,enc] using H

theorem push_many (v s : Bool) (k : Nat) (L B : List Bool) :
    Reach v (D L (3*(k+2)+bit s) B)
      (D (true::(rep W k++false::L)) 3 (s::B)) := by
  let X := rep W k++false::L
  have h1 := dSweep v (k+2) (false::L) (O (bit s)++false::enc B)
  have h1' : run0 (p v) (3*(k+2))
      (atD (false::L) (rep T (k+2)++(O (bit s)++false::enc B))) =
      some (atD (true::true::false::true::true::false::X) (O (bit s)++false::enc B)) := by
    simpa only [X,rep,W,List.cons_append,List.append_assoc] using h1
  have h2 := turn v s (true::true::false::X) (enc B)
  have h3 := eight v (true::true::false::X) (flag s (enc B))
  have h4 := carry v 3 X (false::flag s (enc B))
  have H := join0 (join0 (join0 h1' h2) h3) h4
  apply exactReach (by omega : 0 < 3*(k+2)+(1+2*bit s)+8+(3+4))
  unfold D
  rw [O_add,triples]
  simpa only [X,List.append_assoc,enc] using H

theorem beginPop (v : Bool) (L R : List Bool) :
    run0 (p v) 6 ⟨3,true::false::L,false::R⟩ =
      some (atD (false::true::true::L) R) := by
  cases v <;> rfl

theorem tokenOne (v : Bool) (L R : List Bool) :
    run0 (p v) 4 (atD (false::L) (U++R)) =
      some (atD (false::true::true::L) R) := by rfl

theorem tokenSweep (v : Bool) (j : Nat) (L R : List Bool) :
    run0 (p v) (4*j) (atD (false::L) (rep U j++R)) =
      some (atD (false::(O (2*j)++L)) R) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have h1 := tokenOne v L (rep U j++R)
    have h2 := ih (true::true::L)
    have H := join0 h1 h2
    have e : O (2*j)++true::true::L = O (2*(j+1))++L := by
      rw [show 2*(j+1)=2*j+2 by omega,O_add,List.append_assoc] <;> rfl
    rw [e] at H
    rw [show 4*(j+1)=4+4*j by omega]
    simpa only [rep,List.append_assoc] using H

theorem tokenZero (v : Bool) (L R : List Bool) :
    run0 (p v) 4 (atD (false::L) (false::false::R)) =
      some ⟨0,true::true::L,false::R⟩ := by rfl

theorem enc_ones (j : Nat) (B : List Bool) :
    enc (O j++B) = rep U j++enc B := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [O_succ,List.cons_append,enc,flag,if_true,ih,rep,U] <;> rfl

theorem enc_zero_head (B : List Bool) : enc B = false::(enc B).tail := by
  cases B with
  | nil => rfl
  | cons b B => rfl

theorem pop (v : Bool) (P B : List Bool) (t j : Nat) :
    Reach v (D (O t++false::P) 1 (O j++false::B))
      (D (true::P) (t+2+2*j) B) := by
  let L := O t++false::P
  let R := (enc B).tail
  have eR : enc B = false::R := enc_zero_head B
  have eB : enc (O j++false::B) = rep U j++false::false::R := by
    rw [enc_ones,enc,flag]
    simp only [Bool.false_eq_true,ite_false,eR]
  have h1 := beginPop v L (rep U j++false::false::R)
  have h2 := tokenSweep v j (true::true::L) (false::false::R)
  have h3 := tokenZero v (O (2*j)++true::true::L) R
  have h4 := carry v (t+2+2*j) P (false::R)
  have eL : true::true::(O (2*j)++true::true::L) =
      true::(O (t+2+2*j+1)++false::P) := by
    change true::(O 1++(O (2*j)++(O 2++(O t++false::P)))) = _
    rw [← List.append_assoc (O 2) (O t),← O_add,
        ← List.append_assoc (O (2*j)) (O (2+t)),← O_add,
        ← List.append_assoc (O 1) (O (2*j+(2+t))),← O_add]
    rw [show 1+(2*j+(2+t))=t+2+2*j+1 by omega]
  rw [eL] at h3
  have H := join0 (join0 (join0 h1 h2) h3) h4
  apply exactReach (by omega : 0 < 6+4*j+4+(t+2+2*j+4))
  unfold D
  rw [eB,eR]
  exact H

#print axioms dSweep
#print axioms push_one
#print axioms push_many
#print axioms pop
end BB6.Agent5Extra25
