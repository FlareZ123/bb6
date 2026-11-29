import D1SweepMacro
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace BB6.Agent6D1GapSweep
open BB6Coverage BB6.Agent6D1Direct BB6.Agent6D1PackedTable BB6.Agent3PackedCycle
open BB6.Agent6D1DirectTraceCycle BB6.Agent6D1SweepMacro

/-- A zero-writing rightward transition into an implicit blank. -/
theorem last_clear (x : Nat) (q : Fin 6) (u : Nat) (h : Int)
    (hv : digit x (2*q.val+1)=4*q.val+1) :
    runD x 1 ⟨⟨q,2*u+1,0⟩,h⟩ = some ⟨⟨q,4*u,0⟩,h+1⟩ := by
  have hq := q.isLt
  simp only [runD,stepD,show (2*u+1)%2=1 by omega,hv]
  have hlt : 4*q.val+1 < 24 := by omega
  have hd : (4*q.val+1)%2=1 := by omega
  simp only [hlt,ite_true,hd,Option.bind_some,runD]
  have he : (⟨(4*q.val+1)/4%6,by omega⟩ : Fin 6)=q := Fin.ext (by change (4*q.val+1)/4%6=q.val; omega)
  rw [he]
  congr 3 <;> omega

/-- One return consumes a 100 block after 2n zeros on the left, grows the
    gap by four, and moves the head one cell right. The right half is blank. -/
theorem gap_one (x : Nat) (q t : Fin 6)
    (hq : digit x (2*q.val)=4*t.val+2) (ht : digit x (2*t.val)=4*q.val+2)
    (hr : digit x (2*q.val+1)=4*q.val+1) (n u : Nat) (h : Int) :
    runD x (4*n+1) ⟨⟨q,pref 0 (2*n) (8*u+1),0⟩,h⟩ =
      some ⟨⟨q,pref 0 (2*(n+2)) u,0⟩,h+1⟩ := by
  have h1 := left_pair x q t 0 1 (by decide) (by decide) (by simpa using hq) (by simpa using ht) n (8*u+1) 0 h
  have h2 := right_run x q 1 0 (by decide) (by decide) (by simpa using hr) (2*n) (4*u) 0 (h-(2*n:Int))
  rw [show 2*(4*u)+1=8*u+1 by omega,show h-(2*n:Int)+((2*n:Nat):Int)=h by omega] at h2
  have h3 := last_clear x q (pref 0 (2*n) (4*u)) h hr
  have hh := join (join h1 h2) h3
  rw [show 2*n+2*n+1=4*n+1 by omega] at hh
  have e : 4*pref 0 (2*n) (4*u)=pref 0 (2*(n+2)) u := by
    rw [show 2*(n+2)=2*n+1+1+1+1 by omega]
    rw [pref_succ 0 (2*n+1+1+1) u (by decide),pref_succ 0 (2*n+1+1) u (by decide),pref_succ 0 (2*n+1) u (by decide),pref_succ 0 (2*n) u (by decide)]
    simp only [Nat.add_zero,pref,Nat.zero_mul]
    calc
      4*(2^(2*n)*(4*u)) = (4*4)*(2^(2*n)*u) := by ac_rfl
      _ = 2*(2*(2*(2*(2^(2*n)*u)))) := by omega
  rw [e] at hh
  exact hh

def rep100 : Nat → Nat → Nat
  | 0,u => u
  | k+1,u => 8*rep100 k u+1

def gapCost : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => (4*n+1)+gapCost k (n+2)

theorem gap_repeat (x : Nat) (q t : Fin 6)
    (hq : digit x (2*q.val)=4*t.val+2) (ht : digit x (2*t.val)=4*q.val+2)
    (hr : digit x (2*q.val+1)=4*q.val+1) (k n u : Nat) (h : Int) :
    runD x (gapCost k n) ⟨⟨q,pref 0 (2*n) (rep100 k u),0⟩,h⟩ =
      some ⟨⟨q,pref 0 (2*(n+2*k)) u,0⟩,h+(k:Int)⟩ := by
  induction k generalizing n h with
  | zero => simp [gapCost,rep100,runD]
  | succ k ih =>
    have h1 := gap_one x q t hq ht hr n (rep100 k u) h
    have h2 := ih (n+2) (h+1)
    have H := join h1 h2
    rw [show n+2+2*k=n+2*(k+1) by omega,show h+1+(k:Int)=h+((k+1:Nat):Int) by omega] at H
    exact H

#print axioms gap_one
#print axioms gap_repeat
end BB6.Agent6D1GapSweep
