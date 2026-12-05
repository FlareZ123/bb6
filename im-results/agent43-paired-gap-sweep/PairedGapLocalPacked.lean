import PairedGapLocalExit
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Sentinel packing preserves the list length, including every explicit zero. -/
def sbit (b : Bool) : Nat := if b then 1 else 0
def senc : List Bool → Nat
  | [] => 1
  | b::T => sbit b + 2 * senc T

theorem senc_pos (T : List Bool) : 0 < senc T := by
  induction T with
  | nil => decide
  | cons b T ih => simp only [senc]; omega

theorem senc_eq_one (T : List Bool) : senc T = 1 ↔ T=[] := by
  cases T with
  | nil => simp [senc]
  | cons b T =>
    have h := senc_pos T
    simp only [senc,List.cons_ne_nil,iff_false]
    omega

def shead (a : Nat) : Bool := if a=1 then false else a%2==1
def stail (a : Nat) : Nat := if a=1 then 1 else a/2
theorem shead_senc (T : List Bool) : shead (senc T) = T.headD false := by
  cases T with
  | nil => rfl
  | cons b T =>
    have h : senc (b::T) ≠ 1 := by simp [senc_eq_one]
    rw [shead,if_neg h]
    cases b <;> simp only [senc,sbit,ite_true,ite_false,List.headD_cons]
    · have h' : (0+2*senc T)%2=0 := by omega
      simp [h']
    · have h' : (1+2*senc T)%2=1 := by omega
      simp [h']
theorem stail_senc (T : List Bool) : stail (senc T)=senc T.tail := by
  cases T with
  | nil => rfl
  | cons b T =>
    have h : senc (b::T) ≠ 1 := by simp [senc_eq_one]
    rw [stail,if_neg h]
    cases b <;> simp only [senc,sbit,Bool.false_eq_true,ite_true,ite_false,List.tail_cons] <;> omega

theorem senc_inj (L T : List Bool) (h : senc L = senc T) : L=T := by
  induction L generalizing T with
  | nil =>
    have ht : senc T=1 := h.symm
    exact ((senc_eq_one T).mp ht).symm
  | cons b L ih =>
    cases T with
    | nil =>
      have ht : senc (b::L)=1 := h
      exact False.elim (List.cons_ne_nil _ _ ((senc_eq_one _).mp ht))
    | cons c T =>
      have hc := congrArg shead h
      rw [shead_senc,shead_senc] at hc
      change b=c at hc
      have ht := congrArg stail h
      rw [stail_senc,stail_senc] at ht
      subst c
      exact congrArg (List.cons b) (ih T ht)

structure LocalPacked where
  q : Q
  l : Nat
  s : Bool
  r : Nat
deriving DecidableEq, Repr
inductive PackedLocalResult where
  | inside (c : LocalPacked)
  | crossed (q : Q) (l : Nat)
deriving DecidableEq, Repr

def packLocal (c : Cfg) : LocalPacked := ⟨c.q,senc c.l,c.s,senc c.r⟩
def packLocalResult : LocalResult → PackedLocalResult
  | .inside c => .inside (packLocal c)
  | .crossed q L => .crossed q (senc L)

def packedLocalStep (v : Variant) (c : LocalPacked) : Option PackedLocalResult :=
  match table v c.q c.s with
  | none => none
  | some (w,d,q) =>
    if d then
      if c.r=1 then some (.crossed q (sbit w+2*c.l))
      else some (.inside ⟨q,sbit w+2*c.l,shead c.r,stail c.r⟩)
    else some (.inside ⟨q,stail c.l,shead c.l,sbit w+2*c.r⟩)

theorem packedLocalStep_map (v : Variant) (c : Cfg) :
    packedLocalStep v (packLocal c) = (localStep v c).map packLocalResult := by
  rcases c with ⟨q,L,b,R⟩
  simp only [packedLocalStep,packLocal,localStep]
  cases h : table v q b with
  | none => rfl
  | some z =>
    rcases z with ⟨w,d,q'⟩
    cases d with
    | false =>
      simp only [Bool.false_eq_true,ite_false,shead_senc,stail_senc,Option.map_some,packLocalResult,packLocal,senc]
    | true =>
      cases R with
      | nil => rfl
      | cons c R =>
        have hn : senc (c::R) ≠ 1 := by simp [senc_eq_one]
        simp only [ite_true,if_neg hn,shead_senc,stail_senc,Option.map_some,packLocalResult,packLocal,List.headD_cons,List.tail_cons]
        rfl

def packedLocalIter (v : Variant) : Nat → LocalPacked → Option PackedLocalResult
  | 0,c => some (.inside c)
  | n+1,c =>
    match packedLocalStep v c with
    | none => none
    | some (.inside d) => packedLocalIter v n d
    | some (.crossed q L) => if n=0 then some (.crossed q L) else none

theorem packedLocalIter_map (v : Variant) (n : Nat) (c : Cfg) :
    packedLocalIter v n (packLocal c) = (localIter v n c).map packLocalResult := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [packedLocalIter,packedLocalStep_map,localIter]
    cases h : localStep v c with
    | none => rfl
    | some z =>
      cases z with
      | inside d => exact ih d
      | crossed q L => cases n <;> rfl

theorem packedLocalIter_add_inside (v : Variant) (n m : Nat) (c d : LocalPacked)
    (h : packedLocalIter v n c = some (.inside d)) :
    packedLocalIter v (n+m) c = packedLocalIter v m d := by
  induction n generalizing c with
  | zero =>
    simp only [packedLocalIter,Option.some.injEq,PackedLocalResult.inside.injEq] at h
    subst d
    simp
  | succ n ih =>
    cases hs : packedLocalStep v c with
    | none => simp [packedLocalIter,hs] at h
    | some zz =>
      cases zz with
      | inside c' =>
        rw [Nat.succ_add]
        simp only [packedLocalIter,hs]
        exact ih c' (by simpa only [packedLocalIter,hs] using h)
      | crossed q L =>
        cases n <;> simp [packedLocalIter,hs] at h

theorem packedLocalIter_chain (v : Variant) {n m k : Nat} {c d : LocalPacked} {z : PackedLocalResult}
    (h1 : packedLocalIter v n c=some (.inside d)) (h2 : packedLocalIter v m d=some z)
    (hk : k=n+m) : packedLocalIter v k c=some z := by
  rw [hk,packedLocalIter_add_inside v n m c d h1]
  exact h2

theorem packedLocal_cross (v : Variant) (n : Nat) (q : Q) (W : List Bool) (p : Q) (U : List Bool)
    (h : packedLocalIter v n (packLocal (lc q W [])) = some (.crossed p (senc U)))
    (R : List Bool) : run v n (lc q W R)=some (rc p U R) := by
  rw [packedLocalIter_map] at h
  cases he : localIter v n (lc q W []) with
  | none => simp [he] at h
  | some z =>
    cases z with
    | inside d => simp [he,packLocalResult] at h
    | crossed q' L =>
      simp only [he,Option.map_some,packLocalResult,Option.some.injEq,PackedLocalResult.crossed.injEq] at h
      obtain ⟨rfl,hl⟩ := h
      have hh := senc_inj L U hl
      subst L
      exact localExit_sound v n q W q' U he R

#print axioms packedLocal_cross
#print axioms packedLocalIter_chain
end BB6.Agent43.PairedGapSweep
