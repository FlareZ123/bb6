import H272CutCarry

namespace H272CutFinish
open H272RankBound H272CutPairs H272CutCarry
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lower : Int := 2166395068749415480603705096
def upper : Int := 2166395068749415480838585835

def Basin (a b : Int) : Prop :=
  lower≤a+b ∧ a+b≤upper ∧
  ((a=6 ∧ (a+b)%4=3) ∨ (a=22 ∧ (a+b)%4=0))

def Ray (a b : Int) : Prop := 14≤a ∧ a%4=2 ∧ b=2*a+18

instance (a b : Int) : Decidable (Basin a b) := by unfold Basin; infer_instance
instance (a b : Int) : Decidable (Ray a b) := by unfold Ray; infer_instance

def Safe (a b : Int) : Prop :=
  ∃ c d n r : Int, Reach a b c d n r ∧ (Basin c d ∨ Ray c d)

def finish : Nat → Int → Int → Bool
  | 0,a,b => decide (Basin a b ∨ Ray a b)
  | n+1,a,b =>
    if Basin a b ∨ Ray a b then true else
    match aStep a b with
    | none => false
    | some (c,d,_) => finish n c d

theorem finish_sound {n : Nat} {a b : Int} (h : finish n a b=true) : Safe a b := by
  induction n generalizing a b with
  | zero =>
    exact ⟨a,b,0,0,.refl _ _,of_decide_eq_true h⟩
  | succ n ih =>
    unfold finish at h
    split at h
    next hs => exact ⟨a,b,0,0,.refl _ _,hs⟩
    next _ =>
      split at h
      next => contradiction
      next c d r he =>
        obtain ⟨u,v,k,t,hr,hf⟩ := ih h
        exact ⟨u,v,1+k,r+t,.step he hr,hf⟩

def leaf (eps A : Int) : Bool :=
  if A<12 ∨ cut+eps+5<A ∨ A%2≠0 then true else
  finish 108 (A-6) (cut+eps-A+6)

theorem leaf_sound {eps A : Int} (hi : H272RankBound.Inv (A-6) (cut+eps-A+6))
    (h : leaf eps A=true) : Safe (A-6) (cut+eps-A+6) := by
  unfold leaf at h
  have hn : ¬(A<12 ∨ cut+eps+5<A ∨ A%2≠0) := by unfold H272RankBound.Inv at hi; omega
  rw [if_neg hn] at h
  exact finish_sound h

def chunk (g : Int) : List Int := (guesses 8).map (fun x => 65536*g+x)

theorem guesses_split : guesses 14=(guesses 6).flatMap chunk := by decide +kernel

theorem offset_of_chunks {eps : Int}
    (h : ∀ g∈guesses 6, checkBlock eps (leaf eps) (chunk g)=true) :
    checkOffset eps (leaf eps)=true := by
  unfold checkOffset checkBlock
  rw [guesses_split]
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨u,hu,hg'⟩ := List.mem_flatMap.mp hg
  exact List.all_eq_true.mp (h u hu) g hg'

#print axioms finish_sound
#print axioms leaf_sound
#print axioms offset_of_chunks
end H272CutFinish
