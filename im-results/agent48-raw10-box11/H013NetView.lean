import H013BinaryRipple

namespace H013Separator
open Mode

/-- All information needed by the phase-free recovery rules. The
signature is stored outermost first so padding modifies its head. -/
structure NetView where
  tokens : List ExtendedToken
  size : Nat
  width : Nat
  deriving DecidableEq, Repr

def netView (fs : List ExtendedFrame) (bs : List Bool) : NetView :=
  ⟨(exceptionSignature fs bs).reverse, extendedSize fs bs, bs.length⟩

def NetView.advance (v : NetView) (r : Nat) : NetView :=
  {v with size := v.size-r}

def NetView.push (v : NetView) (t : ExtendedToken) : NetView :=
  match t with
  | .counter n => {v with tokens:=.counter n::v.tokens, size:=2^n*v.size}
  | .sealed n => {v with tokens:=.sealed n::v.tokens, size:=2^n*v.size}
  | .pass => {v with tokens:=.pass::v.tokens}
  | .first | .second => {v with tokens := (if v.size%2=0 then .second else .first)::v.tokens, size := (v.size+1)/2}

def NetView.pad (v : NetView) (n : Nat) : NetView :=
  match v.tokens with
  | [] => {v with size:=2^(n+1)*v.size, width:=v.width+n+1}
  | .counter k::ts => {v with tokens:=.counter (n+1+k)::ts, size:=2^(n+1)*v.size}
  | .sealed k::ts => {v with tokens:=.sealed (n+1+k)::ts, size:=2^(n+1)*v.size}
  | .first::ts => {v with tokens:=.counter n::ts, size:=2^n*(2*v.size-1)}
  | .second::ts => {v with tokens:=.counter n::ts, size:=2^n*(2*v.size)}
  | .pass::ts => {v with tokens:=.sealed (n+1)::ts, size:=2^n*(2*v.size-1)}

theorem ExtendedUpdate.netView_eq {fs gs r} (h : ExtendedUpdate fs r gs)
    {bs cs : List Bool} (hl : cs.length=bs.length)
    (hv : bval cs=bval bs+2*extendedDemand fs r) :
    netView gs cs=(netView fs bs).advance r := by
  have H := h.capacity_sub hl hv
  have he : extendedSize gs cs=extendedSize fs bs-r := by
    unfold extendedSize; omega
  simp [netView,NetView.advance,h.exceptionSignature_eq hl hv,hl,he]

theorem netView_push (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool) :
    netView (t.restoreFrame::fs) bs=(netView fs bs).push t := by
  cases t with
  | counter n =>
    have H := extendedSize_counter (List.replicate n false) fs bs
    simp [bval_zeros] at H
    simp [netView,NetView.push,ExtendedToken.restoreFrame,exceptionSignature,H]
  | sealed n =>
    have H := extendedSize_sealed (List.replicate n false) fs bs
    simp [bval_zeros] at H
    simp [netView,NetView.push,ExtendedToken.restoreFrame,exceptionSignature,H]
  | first => simp [netView,NetView.push,ExtendedToken.restoreFrame,exceptionSignature,extendedSize_double] <;> rfl
  | second => simp [netView,NetView.push,ExtendedToken.restoreFrame,exceptionSignature,extendedSize_double] <;> rfl
  | pass => simp [netView,NetView.push,ExtendedToken.restoreFrame,exceptionSignature,extendedSize_pass]

private theorem pad_exact_scale (p s x a b q : Nat)
    (ha : a+x=p*s) (hb : b+q*x=q*p*s) : b=q*a := by
  have H := congrArg (fun z : Nat => q*z) ha
  simp only [Nat.mul_add,← Nat.mul_assoc] at H
  omega

theorem netView_pad (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (hb : bval bs%2=0) :
    netView (padFrames n fs) (padBottom n fs bs)=(netView fs bs).pad n := by
  cases fs with
  | nil =>
    let cs := List.replicate (n+1) false++bs
    have h1 := extendedSize_nil_even bs hw hb
    have h2 := extendedSize_nil_even cs (by simp [cs] <;> omega) (by simp [cs,List.replicate_succ,bval])
    have hv : bval cs=2^(n+1)*bval bs := by simp [cs,bval_append,bval_zeros]
    have hl : 2^cs.length=2^(n+1)*2^bs.length := by simp [cs,Nat.pow_add]
    rw [hv,hl] at h2
    have H := congrArg (fun z : Nat => 2^(n+1)*z) h1
    simp only [Nat.mul_add] at H
    rw [show 2^(n+1)*(2*extendedSize [] bs)=2*(2^(n+1)*extendedSize [] bs) by ac_rfl] at H
    have he : extendedSize [] cs=2^(n+1)*extendedSize [] bs := by omega
    simp [netView,NetView.pad,padFrames,padBottom,exceptionSignature,← show cs=List.replicate (n+1) false++bs from rfl,he,cs] <;> omega
  | cons f rest =>
    cases f with
    | counter xs =>
      have h1 := extendedSize_counter xs rest bs
      have h2 := extendedSize_counter (List.replicate (n+1) false++xs) rest bs
      simp only [List.length_append,List.length_replicate,Nat.pow_add,bval_append,bval_zeros,
        Nat.zero_add] at h2
      have H := pad_exact_scale _ _ _ _ _ _ h1 h2
      simp [netView,NetView.pad,padFrames,padBottom,exceptionSignature,H,Nat.pow_succ]
    | sealed xs =>
      have h1 := extendedSize_sealed xs rest bs
      have h2 := extendedSize_sealed (List.replicate (n+1) false++xs) rest bs
      simp only [List.length_append,List.length_replicate,Nat.pow_add,bval_append,bval_zeros,
        Nat.zero_add] at h2
      have H := pad_exact_scale _ _ _ _ _ _ h1 h2
      simp [netView,NetView.pad,padFrames,padBottom,exceptionSignature,H,Nat.pow_succ]
    | double =>
      have h1 := extendedSize_double rest bs
      have h2 := extendedSize_counter (List.replicate n false) rest bs
      simp only [List.length_replicate,bval_zeros,Nat.add_zero] at h2
      by_cases hp : extendedSize rest bs%2=0
      · have he : 2*extendedSize (.double::rest) bs=extendedSize rest bs := by omega
        simp [netView,NetView.pad,padFrames,padBottom,exceptionSignature,hp,h2,he]
      · have he : 2*extendedSize (.double::rest) bs-1=extendedSize rest bs := by omega
        simp [netView,NetView.pad,padFrames,padBottom,exceptionSignature,hp,h2,he]
    | pass =>
      have h2 := extendedSize_sealed (List.replicate n false++[true]) rest bs
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        bval_append,bval_zeros,bval,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] at h2
      have H : extendedSize (.sealed (List.replicate n false++[true])::rest) bs=
          2^n*(2*extendedSize rest bs-1) := by
        have hp : 1≤2*extendedSize rest bs := by unfold extendedSize; omega
        rw [Nat.mul_sub,Nat.mul_one,← Nat.mul_assoc] 
        omega
      simp [netView,NetView.pad,padFrames,padBottom,exceptionSignature,H,extendedSize_pass]

#print axioms ExtendedUpdate.netView_eq
#print axioms netView_push
#print axioms netView_pad
end H013Separator
