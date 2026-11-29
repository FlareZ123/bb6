import D1WordSweep
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1WordWindow
open BB6.Agent6D1Direct BB6.Agent6D1WordSweep BB6.Agent3PackedCycle BB6Coverage.Agent50SideCycle

theorem frame_head (d : Bool) (q : Fin 6) (s o : Nat) (h : Int) : (frame d q s o h).h = h := by
  cases d <;> rfl

theorem side_interval (r d : Bool) (b h : Int) (i n : Nat) (hi : i ≤ n)
    (h0 : side r b h) (hn : side r b (shift d h n)) : side r b (shift d h i) := by
  cases r <;> cases d <;> simp [side,shift] at * <;> omega

theorem scan_window (x : Nat) (r d : Bool) (boundary : Int) (n : Nat) (q t : Fin 6) (a b s o : Nat) (h : Int)
    (ha : a < 2^n) (hs : scan x d n q a = some (t,b))
    (h0 : side r boundary h) (hn : side r boundary (shift d h n)) :
    windowD x r boundary n (frame d q (2^n*s+a) o h) = some (frame d t s (2^n*o+b) (shift d h n)) := by
  induction n generalizing q t a b o h with
  | zero =>
    have hz : a=0 := by simp at ha; omega
    subst a
    simp [scan] at hs
    rcases hs with ⟨rfl,rfl⟩
    simp [windowD,shift]
  | succ n ih =>
    simp only [scan] at hs
    cases he : sweepStep x d q (a%2) with
    | none => simp [he] at hs
    | some p =>
      rcases p with ⟨u,w⟩
      cases hr : scan x d n u (a/2) with
      | none => simp [he,hr] at hs
      | some p =>
        rcases p with ⟨v,c⟩
        simp [he,hr] at hs
        rcases hs with ⟨rfl,rfl⟩
        have hinput : 2^(n+1)*s+a = 2*(2^n*s+a/2)+a%2 := by
          rw [Nat.pow_succ, Nat.mul_assoc,show 2*s=s*2 by omega,←Nat.mul_assoc, Nat.mul_comm (2^n*s) 2]
          omega
        rw [hinput,windowD,frame_head,if_pos h0,step_frame x d q u (a%2) w (2^n*s+a/2) o h (by omega) he]
        simp only [Option.bind_some]
        have ha' : a/2 < 2^n := by rw [Nat.pow_succ] at ha; omega
        have h1 := side_interval r d boundary h 1 (n+1) (by omega) h0 hn
        have h2 : side r boundary (shift d (shift d h 1) n) := by rw [shift_add,show 1+n=n+1 by omega]; exact hn
        rw [ih u v (a/2) c (2*o+w) (shift d h 1) ha' hr h1 h2]
        rw [shift_add,show 1+n=n+1 by omega]
        congr 2
        rw [Nat.pow_succ,Nat.mul_add]
        rw [← Nat.mul_assoc]
        omega

theorem repeat_window (x : Nat) (r d : Bool) (boundary : Int) (k n : Nat) (q : Fin 6) (a b s o : Nat) (h : Int)
    (hk : 0 < k) (ha : a < 2^k) (hs : scan x d k q a = some (q,b))
    (h0 : side r boundary h) (hn : side r boundary (shift d h (k*n))) :
    windowD x r boundary (k*n) (frame d q (rep k a n s) o h) = some (frame d q s (rep k b n o) (shift d h (k*n))) := by
  induction n generalizing o h with
  | zero => simp [windowD,rep_zero,shift]
  | succ n ih =>
    have h1 := side_interval r d boundary h k (k*(n+1)) (by rw [Nat.mul_succ]; omega) h0 hn
    have h2 : side r boundary (shift d (shift d h k) (k*n)) := by rw [shift_add,show k+k*n=k*(n+1) by rw [Nat.mul_succ,Nat.add_comm]]; exact hn
    rw [rep_succ _ _ _ _ hk,show k*(n+1)=k+k*n by rw [Nat.mul_succ,Nat.add_comm],BB6.Agent6D1DirectTraceCycle.window_add,
      scan_window x r d boundary k q q a b (rep k a n s) o h ha hs h0 h1]
    simp only [Option.bind_some]
    rw [ih _ _ h1 h2,rep_cons _ _ _ _ hk,rep_succ _ _ _ _ hk,shift_add]

def windowAction (x : Nat) (r : Bool) (boundary : Int) (z : H) : Action → Option H
  | .raw n => windowD x r boundary n z
  | .block d k a n =>
    if side r boundary z.h ∧ side r boundary (shift d z.h (k*n)) then action x z (.block d k a n) else none

theorem windowAction_sound (x : Nat) (r : Bool) (boundary : Int) (z t : H) (a : Action)
    (ha : windowAction x r boundary z a = some t) : windowD x r boundary a.cost z = some t := by
  cases a with
  | raw n => exact ha
  | block d k a n =>
    simp only [windowAction] at ha
    split at ha
    · rename_i hside
      simp only [action] at ha
      cases he : scan x d k z.p.q a with
      | none => simp [he] at ha
      | some p =>
        rcases p with ⟨q,b⟩
        simp only [he] at ha
        split at ha
        · rename_i hc
          simp only [Option.some.injEq] at ha
          subst t
          have hq := hc.2.2.1
          subst q
          have hr := repeat_window x r d boundary k n z.p.q a b (scanned d z / (2^k)^n) (other d z) z.h hc.1 hc.2.1 he hside.1 hside.2
          rw [← hc.2.2.2,frame_halves] at hr
          exact hr
        · contradiction
    · contradiction

def windowEval (x : Nat) (r : Bool) (boundary : Int) : List Action → H → Option H
  | [],z => some z
  | a::as,z => (windowAction x r boundary z a).bind (windowEval x r boundary as)

theorem windowEval_sound (x : Nat) (r : Bool) (boundary : Int) (as : List Action) (z t : H)
    (h : windowEval x r boundary as z = some t) : windowD x r boundary (cost as) z = some t := by
  induction as generalizing z with
  | nil => exact h
  | cons a as ih =>
    simp only [windowEval] at h
    cases e : windowAction x r boundary z a with
    | none => simp [e] at h
    | some u =>
      simp only [e,Option.bind_some] at h
      exact BB6.Agent6D1DirectTraceCycle.window_join (windowAction_sound x r boundary z u a e) (ih u h)

#print axioms scan_window
#print axioms repeat_window
#print axioms windowEval_sound
end BB6.Agent6D1WordWindow
