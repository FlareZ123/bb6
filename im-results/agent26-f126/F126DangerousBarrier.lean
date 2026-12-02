import F126DeepBarrier
import F126TraceLift

namespace BB6.Agent26F126DangerousBarrier
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks BB6Coverage.Agent50Zipper
open BB6.Agent26F126RunTotal BB6.Agent26F126ShallowClosure
open BB6.Agent26F126ShallowSafety (Post marked hit_one1)
open BB6.Agent26F126TraceLift (even_gate)

def danger (u l q a x : Nat) (rs : Runs) : Word :=
  ⟨u,false,(1,2*l)::(4*q+2,a)::(1,x)::rs⟩

/-- Each zero reset drains four zeros of the longer barrier and adds eight
ones to the first run, while preserving the endangered run exactly. -/
theorem drain_zero (u l q a x : Nat) (rs : Runs)
    (hu : 12≤u) (he : u%2=0) (hl : 3≤l) :
    next (danger u l (q+1) a x rs) =
      some (danger (3*(u/2)) (l+4) q a x rs) := by
  have hp : (2*l-3)%2=1 := by omega
  have hb : 2*((2*l-3)/2)+4=2*l := by omega
  simp [next,ordinary,danger,proper,scan,pick,need,Gap.base,Gap.extra,
    wideTurn,turnBuf,turnSize,right,hu,he,
    show 0<2*l by omega,show 3≤2*l by omega,hp,hb,
    show 4≤4*(q+1)+2 by omega,show 4*(q+1)+2≠4 by omega,
    show 4*(q+1)+2-4=4*q+2 by omega,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show 2*l+1+6+1=2*(l+4) by omega,show 0<2*(l+4) by omega]

private theorem powmul_ge (b q v : Nat) (hb : 1≤b) : v≤b^q*v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    have h : v≤b*v := by
      simpa using Nat.mul_le_mul_right v hb
    exact Nat.le_trans ih (Nat.mul_le_mul_left (b^q) h)

/-- The entire arbitrary-length all-zero reset prefix has a closed form. -/
theorem drain_walk (q v l a x : Nat) (rs : Runs)
    (hv : 12≤v) (hl : 3≤l) :
    walk q (danger (2^q*v) l q a x rs) =
      some (danger (3^q*v) (l+4*q) 0 a x rs) := by
  induction q generalizing v l with
  | zero => simp [walk]
  | succ q ih =>
    have he : 2^(q+1)*v=2*(2^q*v) := by rw [Nat.pow_succ]; ac_rfl
    have hu : 12≤2^(q+1)*v := Nat.le_trans hv (powmul_ge 2 (q+1) v (by decide))
    have hm : (2^(q+1)*v)%2=0 := by rw [he]; omega
    have hn := drain_zero (2^(q+1)*v) l q a x rs hu hm hl
    have hc : 3*(2^(q+1)*v/2)=2^q*(3*v) := by
      rw [he,show 2*(2^q*v)/2=2^q*v by omega]
      ac_rfl
    simp only [walk,hn,Option.bind_some,hc]
    rw [ih (3*v) (l+4) (by omega) (by omega)]
    rw [show 3^q*(3*v)=3^(q+1)*v by rw [Nat.pow_succ,Nat.mul_assoc]]
    rw [show l+4+4*q=l+4*(q+1) by omega]

/-- At gap two the two even prefix runs are crossed, and the marker of
length five is hit for the second time. -/
theorem hit_two_zero (v l a : Nat) (rs : Runs)
    (hv : 6≤v) (hl : 3≤l) (ha : 2≤a) :
    next (danger (2*v) l 0 (2*a) 5 rs) =
      some ⟨3*v,false,(1,2*l+2*a+7)::(1,4)::rs⟩ := by
  have hp : (2*l-3)%2=1 := by omega
  have hb : 2*((2*l-3)/2)+4=2*l := by omega
  have hp2 : (2*a-4)%2=0 := by omega
  have hb2 : 2*((2*a-4)/2)+3=2*a-1 := by omega
  simp [next,ordinary,danger,proper,scan,pick,need,Gap.base,Gap.extra,right,
    show 12≤2*v by omega,show 0<2*l by omega,show 3≤2*l by omega,hp,hb,
    show 4≤2*a by omega,hp2,hb2,
    show 2*(2*v)-5≠2 by omega,show 2*(2*v)-5-2=2*(2*v)-7 by omega,
    show 2*l+(2*a-1+3+4)+1=2*l+2*a+7 by omega,
    show 0<2*l+2*a+7 by omega,show 2*v%2=0 by omega,show 2*v/2=v by omega]

/-- The shallow equation remains valid at length three; the surviving
length two is precisely the even-head E0 gate. -/
theorem hit_one3_two (u a : Nat) (rs : Runs)
    (hu : 12≤u) (ha : 2≤a) (heven : a%2=0) :
    next (marked u (.one3 a) 3 rs) =
      some (marked (u+a/2+3) (.tip false) 2 rs) := by
  have hp : (a-2)%2=0 := by omega
  have hb : 2*((a-2)/2)+2=a := by omega
  have hy : 2*u-5+(a+3+4)=2*u+a+2 := by omega
  have hy3 : 2*u+a+2≠3 := by omega
  have hg : 2*u-4+2≤2*u+a+2 := by omega
  have hc : (2*u+a+2+5)/2=u+a/2+3 := by omega
  have hm : (2*u+a+2)%2=0 := by omega
  simp [next,ordinary,marked,Post.mode,Post.runs,proper,scan,pick,need,Gap.base,Gap.extra,
    right,tip,coordinate,hu,show 0<a by omega,ha,hp,hb,hy,hy3,hg,hc,hm]

private theorem odd_powmul (q d : Nat) : (3^q*(2*d+1))%2=1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ,show 3^q*3*(2*d+1)=3*(3^q*(2*d+1)) by ac_rfl]
    omega

/-- A longer barrier with an exact 2-adic head valuation causes a
finite undefined transition in the original partial table. No bound on
the barrier length is assumed. The suffix is arbitrary beyond its
first positive gap. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dangerous_barrier_halts (q d l a g z : Nat) (rs : Runs)
    (hd : 6≤d) (hl : 3≤l) (ha : 2≤a) :
    ∃ t, run0 p t (rightBlank (render
      (danger (2^(q+1)*(2*d+1)) l q (2*a) 5 ((g+1,z)::rs))))=none := by
  let v := 3^q*(2*d+1)
  let L := l+4*q
  let tail : Runs := (g+1,z)::rs
  have hv : 12≤v := Nat.le_trans (by omega) (powmul_ge 3 q (2*d+1) (by decide))
  have hl' : 3≤L := by dsimp [L]; omega
  have hvo : v%2=1 := odd_powmul q d
  have h0 := drain_walk q (2*(2*d+1)) l (2*a) 5 tail (by omega) hl
  have hi : 2^q*(2*(2*d+1))=2^(q+1)*(2*d+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
  have ho : 3^q*(2*(2*d+1))=2*v := by dsimp [v]; ac_rfl
  rw [hi,ho] at h0
  change walk q (danger (2^(q+1)*(2*d+1)) l q (2*a) 5 tail) =
    some (danger (2*v) L 0 (2*a) 5 tail) at h0
  have h1 := hit_two_zero v L a tail (by omega) hl' ha
  have h2 := hit_one1 (3*v) (2*L+2*a+7) 4 tail (by omega) (by omega) (by omega) (by decide)
  have hodd : (3*v)%2=1 := by omega
  simp only [marked,Post.mode,Post.runs,hodd] at h2
  have h3 := hit_one3_two (3*(3*v/2)) (2*L+2*a+12) tail (by omega) (by omega) (by omega)
  simp only [marked,Post.mode,Post.runs] at h3
  have hc : 2*L+2*a+7+5=2*L+2*a+12 := by omega
  rw [hc] at h2
  have hgap : 1+2*1=3 := by decide
  rw [hgap] at h2
  let w : Word := ⟨3*(3*v/2)+(2*L+2*a+12)/2+3,false,(1,2)::tail⟩
  have h4 : walk 3 (danger (2*v) L 0 (2*a) 5 tail)=some w := by
    rw [walk,h1]
    change walk 2 ⟨3*v,false,(1,2*L+2*a+7)::(1,4)::tail⟩=some w
    rw [walk,h2]
    change walk 1 ⟨3*(3*v/2),false,(3,2*L+2*a+12)::(1,3)::tail⟩=some w
    rw [walk,h3]
    rfl
  obtain ⟨s,_,hs⟩ := walk_sound _ _ _ h0
  obtain ⟨t,_,ht⟩ := walk_sound _ _ _ h4
  have hgate := even_gate w.u g z rs (by dsimp [w]; omega)
  refine ⟨s+t+(17+8*(w.u-4)),?_⟩
  rw [run0_add,join0 hs ht]
  exact hgate

#print axioms drain_zero
#print axioms drain_walk
#print axioms hit_two_zero
#print axioms hit_one3_two
#print axioms dangerous_barrier_halts
end BB6.Agent26F126DangerousBarrier
