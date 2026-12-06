import H013CSeal

namespace H013Separator
open Mode

/-- Stable C-service grammar. Every layer is a binary counter with two
deeper C calls per wrap, regardless of its delimiter encoding. -/
inductive CFrame where
  | ordinary (bits : List Bool)
  | sealed (low : List Bool) (high : Bool)
  deriving Repr

def CFrame.width : CFrame → Nat
  | .ordinary bs => bs.length
  | .sealed bs _ => bs.length+1

def CFrame.val : CFrame → Nat
  | .ordinary bs => bval bs
  | .sealed bs h => cSealVal bs h

def CFrame.pop : CFrame → Nat
  | .ordinary bs => H013Separator.pop bs
  | .sealed bs h => cSealPop bs h

def CFrame.word (f : CFrame) (L : List Nat) : List Nat :=
  match f with
  | .ordinary bs => cLayer bs L
  | .sealed bs h => cSeal bs h L

def CFrame.isSealed : CFrame → Bool
  | .ordinary _ => false
  | .sealed _ _ => true

theorem CFrame.good (f : CFrame) {L : List Nat} (h : GoodWord L) :
    GoodWord (f.word L) := by
  cases f with
  | ordinary bs => exact cLayer_good bs h
  | sealed bs b => exact cSeal_good bs b h

theorem CFrame.bound (f : CFrame) : f.val<2^f.width := by
  cases f with
  | ordinary bs => exact bval_bound bs
  | sealed bs h => exact cSealVal_bound bs h

def CFrame.wraps (f : CFrame) (r : Nat) : Nat := (f.val+r)/2^f.width

/-- One general range theorem, with exact ordinary and sealed wrap clocks.
The two natural-number terms on opposite sides encode a signed correction. -/
theorem CFrame.range (f : CFrame) (r : Nat) {k L M}
    (ht : NormIter Reply.c (2*f.wraps r) k L M) (hi : GoodWord L) :
    ∃ (g : CFrame) (K : Nat), g.width=f.width ∧ g.val=(f.val+r)%2^f.width ∧
      g.isSealed=f.isSealed ∧
      K+10*g.pop+(if f.isSealed then 2*f.wraps r else 0)=
        15*r+10*f.pop+k+(if f.isSealed then 0 else 2*f.wraps r) ∧
      NormIter Reply.c r K (f.word L) (g.word M) := by
  cases f with
  | ordinary bs =>
    obtain ⟨cs,K,hl,hv,hk,hr⟩ := cLayer_range_div r bs ht hi
    exact ⟨.ordinary cs,K,hl,hv,rfl,by simp [CFrame.pop,CFrame.isSealed,CFrame.wraps,CFrame.val,CFrame.width] at hk ⊢; omega,hr⟩
  | sealed bs h =>
    obtain ⟨cs,g,K,hl,hv,hk,hr⟩ := cSeal_range r bs h ht hi
      (Nat.div_add_mod _ _).symm (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    exact ⟨.sealed cs g,K,by simp [CFrame.width,hl],hv,rfl,by simpa [CFrame.pop,CFrame.isSealed,CFrame.wraps,CFrame.val,CFrame.width] using hk,hr⟩

def cNetWord : List CFrame → List Nat → List Nat
  | [],L => L
  | f::fs,L => f.word (cNetWord fs L)

theorem cNet_good (fs : List CFrame) {L : List Nat} (hi : GoodWord L) :
    GoodWord (cNetWord fs L) := by
  induction fs with
  | nil => exact hi
  | cons f fs ih => exact f.good ih

def cNetDemand : List CFrame → Nat → Nat
  | [],r => r
  | f::fs,r => cNetDemand fs (2*f.wraps r)

def cNetCost : List CFrame → Nat → Nat
  | [],_ => 0
  | f::fs,r => 15*r+(if f.isSealed then 0 else 2*f.wraps r)+cNetCost fs (2*f.wraps r)

def cNetCorrection : List CFrame → Nat → Nat
  | [],_ => 0
  | f::fs,r => (if f.isSealed then 2*f.wraps r else 0)+cNetCorrection fs (2*f.wraps r)

def cNetPop : List CFrame → Nat
  | [] => 0
  | f::fs => f.pop+cNetPop fs

inductive CNetUpdate : List CFrame → Nat → List CFrame → Prop where
  | nil (r : Nat) : CNetUpdate [] r []
  | cons {f g fs gs r} : g.width=f.width →
      g.val=(f.val+r)%2^f.width → g.isSealed=f.isSealed →
      CNetUpdate fs (2*f.wraps r) gs → CNetUpdate (f::fs) r (g::gs)

theorem cNet_range (fs : List CFrame) (r : Nat) {k L M}
    (ht : NormIter Reply.c (cNetDemand fs r) k L M) (hi : GoodWord L) :
    ∃ gs K, CNetUpdate fs r gs ∧
      K+10*cNetPop gs+cNetCorrection fs r=cNetCost fs r+10*cNetPop fs+k ∧
      NormIter Reply.c r K (cNetWord fs L) (cNetWord gs M) := by
  induction fs generalizing r k L M with
  | nil => exact ⟨[],k,.nil _,by simp [cNetPop,cNetCost,cNetCorrection],ht⟩
  | cons f fs ih =>
    obtain ⟨gs,k1,hu,hk,h1⟩ := ih (2*f.wraps r) ht hi
    obtain ⟨g,K,hw,hv,hs,hc,h2⟩ := f.range r h1 (cNet_good fs hi)
    refine ⟨g::gs,K,.cons hw hv hs hu,?_,h2⟩
    simp only [cNetPop,cNetCost,cNetCorrection,Nat.mul_add]
    omega

/-- Exact ordinary binary bottom capacity; valid for arbitrary mixtures of
ordinary and sealed layers, with no phase parity premise. -/
def cNetSize : List CFrame → List Bool → Nat
  | [],bs => 2^bs.length-bval bs
  | f::fs,bs => 2^f.width*((cNetSize fs bs+1)/2)-f.val

theorem cNetSize_iff (fs : List CFrame) (bs : List Bool) (r : Nat) :
    r<cNetSize fs bs ↔ bval bs+cNetDemand fs r<2^bs.length := by
  induction fs generalizing r with
  | nil => simp only [cNetSize,cNetDemand]; omega
  | cons f fs ih =>
    simp only [cNetSize,cNetDemand,CFrame.wraps]
    rw [← ih]
    have hp : 0<2^f.width := Nat.pow_pos (by decide)
    have h : 2*((f.val+r)/2^f.width)<cNetSize fs bs ↔
        (f.val+r)/2^f.width<(cNetSize fs bs+1)/2 := by omega
    rw [h,Nat.div_lt_iff_lt_mul hp,Nat.mul_comm ((cNetSize fs bs+1)/2)]
    omega

theorem cNetSize_pos (fs : List CFrame) (bs : List Bool) : 0<cNetSize fs bs := by
  induction fs with
  | nil => have h := bval_bound bs; simp only [cNetSize]; omega
  | cons f fs ih =>
    have h := f.bound
    have H := Nat.mul_le_mul_left (2^f.width) (show 1≤(cNetSize fs bs+1)/2 by omega)
    simp only [Nat.mul_one] at H
    simp only [cNetSize]
    omega

theorem CNetUpdate.demand_add {fs gs r} (h : CNetUpdate fs r gs) (s : Nat) :
    cNetDemand fs (r+s)=cNetDemand fs r+cNetDemand gs s := by
  induction h generalizing s with
  | nil r => simp [cNetDemand]
  | @cons f g fs gs r hw hv hs hu ih =>
    simp only [cNetDemand,CFrame.wraps] at *
    have he : (f.val+(r+s))/2^f.width =
        (f.val+r)/2^f.width+(g.val+s)/2^g.width := by
      rw [hw,hv]
      have hd := Nat.div_add_mod (f.val+r) (2^f.width)
      have hh : f.val+(r+s) =
          ((f.val+r)%2^f.width+s)+2^f.width*((f.val+r)/2^f.width) := by omega
      rw [hh,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_comm]
    rw [he,Nat.mul_add,ih]

theorem CNetUpdate.size_sub {fs gs r bs cs}
    (hu : CNetUpdate fs r gs) (hl : cs.length=bs.length)
    (hv : bval cs=bval bs+cNetDemand fs r) : r+cNetSize gs cs=cNetSize fs bs := by
  have h (s : Nat) : s<cNetSize gs cs ↔ r+s<cNetSize fs bs := by
    rw [cNetSize_iff,cNetSize_iff,hl,hv,hu.demand_add]
    omega
  have ha := (h (cNetSize gs cs)).2
  have hb := (h (cNetSize gs cs-1)).1 (by have hp := cNetSize_pos gs cs; omega)
  omega

theorem cNet_binary_range (fs : List CFrame) (r : Nat) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hfit : r<cNetSize fs bs) :
    ∃ gs cs K, CNetUpdate fs r gs ∧ cs.length=bs.length ∧
      bval cs=bval bs+cNetDemand fs r ∧ r+cNetSize gs cs=cNetSize fs bs ∧
      K+10*(cNetPop gs+pop cs)+cNetCorrection fs r=
        cNetCost fs r+15*cNetDemand fs r+10*(cNetPop fs+pop bs) ∧
      NormIter Reply.c r K (cNetWord fs (bitsL bs++T)) (cNetWord gs (bitsL cs++T)) := by
  obtain ⟨cs,k,hl,hv,hk,h1⟩ := binary_norm_range (cNetDemand fs r) bs T hT
    ((cNetSize_iff fs bs r).1 hfit)
  obtain ⟨gs,K,hu,hc,h2⟩ := cNet_range fs r h1 (good_append (bits_good bs) hT)
  exact ⟨gs,cs,K,hu,hl,hv,hu.size_sub hl hv,by omega,h2⟩

/-- A leading 1 changes the service from C to F, at a demand of exactly two
C calls per F response. This includes nested ordinary and sealed C layers. -/
theorem cNet_F_marker : TypedMarker [1] Reply.c Reply.f 2 13 := by
  apply TypedMarker.of_context (by simp [GoodWord,allowed])
  exact ctxEval_sound (fuel := 50) (by decide +kernel)

theorem cNet_F_range (fs : List CFrame) (r : Nat) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hfit : 2*r<cNetSize fs bs) :
    ∃ gs cs K, CNetUpdate fs (2*r) gs ∧ cs.length=bs.length ∧
      bval cs=bval bs+cNetDemand fs (2*r) ∧ 2*r+cNetSize gs cs=cNetSize fs bs ∧
      FIter r K (1::cNetWord fs (bitsL bs++T)) (1::cNetWord gs (bitsL cs++T)) := by
  obtain ⟨gs,cs,k,hu,hl,hv,hs,hk,ht⟩ := cNet_binary_range fs (2*r) bs T hT hfit
  exact ⟨gs,cs,13*r+k,hu,hl,hv,hs,
    (cNet_F_marker.lift ht (cNet_good fs (good_append (bits_good bs) hT))).toF⟩

#print axioms cNet_binary_range
#print axioms cNet_F_range

end H013Separator
