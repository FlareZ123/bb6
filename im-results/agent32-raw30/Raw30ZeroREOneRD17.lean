import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD17
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => none
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def ones : List Bool → Nat
  | [] => 0
  | true::L => 1+ones L
  | false::L => ones L

-- Exactly the finite words without 00, ending in 1 if nonempty, and
-- having an odd terminal run whenever a delimiter occurs.
inductive LS : List Bool → Prop
  | nil : LS []
  | one (L : List Bool) : LS L → LS (true::L)
  | zero (L : List Bool) : LS L → (false ∈ L ∨ ones L % 2 = 0) →
      LS (false::true::L)

theorem leftOne {L : List Bool} (h : LS (true::L)) : LS L := by
  cases h with
  | one _ h => exact h

theorem leftZero {L : List Bool} (h : LS (false::L)) :
    ∃ U, L=true::U ∧ LS U ∧ (false ∈ U ∨ ones U % 2 = 0) := by
  cases h with
  | zero U hu hp => exact ⟨U,rfl,hu,hp⟩

def Zeros (n : Nat) := rep [false] n
def Pair (n : Nat) := rep [false,false] n

inductive Tail : List Bool → Prop
  | blank (n : Nat) : Tail (Zeros n)
  | block (n : Nat) (W : List Bool) : Tail W →
      Tail (false::(Pair n ++ true::true::W))

-- Right halves exclude the scanned 0. In particular a length-three
-- gap is admissible only when the left word still contains a delimiter.
inductive OtherR (L : List Bool) : List Bool → Prop
  | blank (n : Nat) : OtherR L (Zeros n)
  | gap3 (W : List Bool) : Tail W → false ∈ L →
      OtherR L (Pair 1 ++ true::true::W)
  | gap5 (W : List Bool) : Tail W →
      OtherR L (Pair 2 ++ true::true::W)
  | large (n : Nat) (W : List Bool) : Tail W →
      OtherR L (Pair (n+3) ++ true::true::W)

def Head0 (l L : List Bool) : Prop :=
  l=false::L ∨ (l=[] ∧ L=[])
def Three (L : List Bool) : Prop := ∃ T, L=true::true::true::T

inductive Inv : Z0 → Prop
  | other (L l R : List Bool) : LS L → ones L % 2 = 0 →
      Head0 l L → OtherR L R → Inv ⟨0,l,R⟩
  | one (L W : List Bool) : LS L → ones L % 2 = 1 → Three L →
      Tail W → Inv ⟨0,false::L,true::true::W⟩
  | sweep (L W : List Bool) (k : Nat) : LS L → ones L % 2 = 1 →
      (k=0 → Three L) → Tail W → Inv ⟨0,true::L,Pair k ++ true::true::W⟩

def Live (x y : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t x = some y

theorem gapAfter (L W : List Bool) (k : Nat) (hw : Tail W)
    (hd : k=0 → false ∈ L) :
    OtherR L (Pair (k+1)++true::true::W) := by
  cases k with
  | zero => exact OtherR.gap3 W hw (hd rfl)
  | succ k =>
    cases k with
    | zero => exact OtherR.gap5 W hw
    | succ k => exact OtherR.large k W hw

theorem pushAfter (L W : List Bool) (hw : Tail W) (hd : false ∈ L) :
    OtherR L (false::W) := by
  cases hw with
  | blank n => exact OtherR.blank (n+1)
  | block n T ht =>
    exact gapAfter L T n ht (fun _ => hd)

theorem gapThree (l L W : List Bool) (hh : Head0 l L) :
    run0 table 5 ⟨0,l,Pair 1++true::true::W⟩ =
      some ⟨0,false::false::true::true::L,false::W⟩ := by
  rcases hh with rfl | ⟨rfl,rfl⟩ <;> rfl

theorem gapFive (l L W : List Bool) (hh : Head0 l L) :
    run0 table 9 ⟨0,l,Pair 2++true::true::W⟩ =
      some ⟨0,false::true::false::true::true::true::L,false::W⟩ := by
  rcases hh with rfl | ⟨rfl,rfl⟩ <;> rfl

theorem gapLarge (l L W : List Bool) (n : Nat) (hh : Head0 l L) :
    run0 table 9 ⟨0,l,Pair (n+3)++true::true::W⟩ =
      some ⟨0,false::true::true::true::L,true::true::false::(Pair n++true::true::W)⟩ := by
  rcases hh with rfl | ⟨rfl,rfl⟩ <;> rfl

theorem blankRight (l L : List Bool) (n : Nat) (hh : Head0 l L) :
    ∃ m, run0 table 9 ⟨0,l,Zeros n⟩ =
      some ⟨0,false::true::true::true::L,true::true::Zeros m⟩ := by
  rcases hh with rfl | ⟨rfl,rfl⟩
  all_goals
    cases n with
    | zero => exact ⟨0,rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨0,rfl⟩
      | succ n =>
        cases n with
        | zero => exact ⟨0,rfl⟩
        | succ n =>
          cases n with
          | zero => exact ⟨0,rfl⟩
          | succ n =>
            cases n with
            | zero => exact ⟨0,rfl⟩
            | succ n => exact ⟨n,rfl⟩

theorem growOther (L l R : List Bool) (hL : LS L) (he : ones L%2=0)
    (hh : Head0 l L) (hR : OtherR L R) :
    ∃ z, Inv z ∧ Live ⟨0,l,R⟩ z := by
  cases hR with
  | blank n =>
    obtain ⟨m,h⟩ := blankRight l L n hh
    refine ⟨_,Inv.one _ _ (LS.one _ (LS.one _ (LS.one _ hL))) ?_ ⟨L,rfl⟩ (Tail.blank m),⟨9,by omega,h⟩⟩
    simp only [ones]; omega
  | gap3 W hw hd =>
    let U := false::true::true::L
    have hu : LS U := LS.zero _ (LS.one _ hL) (Or.inl (by simp [hd]))
    have hpar : ones U%2=0 := by simp only [U,ones]; omega
    exact ⟨_,Inv.other U _ _ hu hpar (Or.inl rfl)
      (pushAfter U W hw (by simp [U])),⟨5,by omega,gapThree l L W hh⟩⟩
  | gap5 W hw =>
    let U := true::false::true::true::true::L
    have hu : LS U := LS.one _ (LS.zero _ (LS.one _ (LS.one _ hL))
      (Or.inr (by simp only [ones]; omega)))
    have hpar : ones U%2=0 := by simp only [U,ones]; omega
    exact ⟨_,Inv.other U _ _ hu hpar (Or.inl rfl)
      (pushAfter U W hw (by simp [U])),⟨9,by omega,gapFive l L W hh⟩⟩
  | large n W hw =>
    refine ⟨_,Inv.one _ _ (LS.one _ (LS.one _ (LS.one _ hL))) ?_ ⟨L,rfl⟩
      (Tail.block n W hw),⟨9,by omega,gapLarge l L W n hh⟩⟩
    simp only [ones]; omega

theorem growSweep (L W : List Bool) (k : Nat) (hL : LS L) (hp : ones L%2=1)
    (hThree : k=0 → Three L) (hw : Tail W) :
    ∃ z, Inv z ∧ Live ⟨0,true::L,Pair k++true::true::W⟩ z := by
  cases L with
  | nil => simp [ones] at hp
  | cons bit L =>
    cases bit with
    | false =>
      obtain ⟨U,rfl,hu,_⟩ := leftZero hL
      have hk : k ≠ 0 := by
        intro e
        obtain ⟨T,h⟩ := hThree e
        cases h
      have hpar : ones U%2=0 := by simp only [ones] at hp; omega
      exact ⟨_,Inv.other U _ _ hu hpar (Or.inl rfl)
        (gapAfter U W k hw (fun e => False.elim (hk e))),⟨4,by omega,rfl⟩⟩
    | true =>
      cases L with
      | nil =>
        have hk : k ≠ 0 := by
          intro e
          obtain ⟨T,h⟩ := hThree e
          cases h
        exact ⟨_,Inv.other [] [] _ LS.nil (by rfl) (Or.inr ⟨rfl,rfl⟩)
          (gapAfter [] W k hw (fun e => False.elim (hk e))),⟨2,by omega,rfl⟩⟩
      | cons bit L =>
        cases bit with
        | true =>
          have hu := leftOne (leftOne hL)
          have hpar : ones L%2=1 := by simp only [ones] at hp; omega
          exact ⟨_,Inv.sweep L W (k+1) hu hpar (by omega) hw,⟨2,by omega,rfl⟩⟩
        | false =>
          obtain ⟨U,rfl,hu,hd⟩ := leftZero (leftOne hL)
          have hpar : ones (true::U)%2=0 := by simp only [ones] at hp ⊢; omega
          have hd' : false ∈ true::U := by
            rcases hd with hd | he
            · simp [hd]
            · simp only [ones] at hp
              omega
          exact ⟨_,Inv.other (true::U) _ _ (LS.one _ hu) hpar (Or.inl rfl)
            (gapAfter _ W k hw (fun _ => hd')),⟨2,by omega,rfl⟩⟩

theorem grow (z : Z0) (h : Inv z) : ∃ z', Inv z' ∧ Live z z' := by
  cases h with
  | other L l R hL he hh hR => exact growOther L l R hL he hh hR
  | one L W hL hp ht hw =>
    exact ⟨_,Inv.sweep L W 0 hL hp (fun _ => ht) hw,⟨2,by omega,rfl⟩⟩
  | sweep L W k hL hp ht hw => exact growSweep L W k hL hp ht hw

theorem seed : Inv ⟨0,[],[]⟩ :=
  Inv.other [] [] [] LS.nil rfl (Or.inr ⟨rfl,rfl⟩) (OtherR.blank 0)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k ≤ t ∧ Inv z ∧ run0 table t ⟨0,[],[]⟩ = some z := by
    intro k
    induction k with
    | zero => exact ⟨0,_,by omega,seed,rfl⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hz,hr⟩ := ih
      obtain ⟨z',hz',s,hs,h⟩ := grow z hz
      exact ⟨t+s,z',by omega,hz',join0 hr h⟩
  intro n
  obtain ⟨t,z,ht,_,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some z :=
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
end BB6.Agent32Raw30ZeroREOneRD17
