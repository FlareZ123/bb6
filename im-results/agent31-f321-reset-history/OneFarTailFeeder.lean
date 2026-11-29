import OneFarFeeder
import Lean.Elab.Tactic.Omega

/-! Complete one-Far feeder equations with a nonempty final High block.
The trailing block admits a uniform upper bound by modular cancellation. -/
set_option maxHeartbeats 300000
namespace BB6.Agent31F321ResetHistory
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart

theorem split_run {u v : List Letter} {a d A D : Nat}
    (hw : Run (u++v) a d A D) :
    ∃ r c, Run u a d r c ∧ Run v r c A D := by
  induction u generalizing a d with
  | nil => exact ⟨a,d,Run.nil a d,hw⟩
  | cons z u ih =>
    cases z with
    | high =>
      cases hw with
      | high hg ht =>
        obtain ⟨r,c,hr,hv⟩ := ih ht
        exact ⟨r,c,Run.high hg hr,hv⟩
    | far =>
      cases hw with
      | far h1 h2 ht =>
        obtain ⟨r,c,hr,hv⟩ := ih ht
        exact ⟨r,c,Run.far h1 h2 hr,hv⟩

private theorem twoPow_ge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem twoPow_mod3 (n : Nat) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem trailing_bound_num {k b z Q : Nat}
    (hb : b≤scaleExp k) (hz : 2^b*z<7*2^scaleExp k)
    (hQ : Q=64 ∨ Q=92)
    (he : 7*(3*2^b+1)*z=Q*2^scaleExp k+126*k+300+21*b) :
    2*b<scaleExp k+6 := by
  by_cases hc : 2*b<scaleExp k+6
  · exact hc
  exfalso
  let m := scaleExp k
  let T := 2^b
  let P := 2^m
  let L := 126*k+300+21*b
  have hm : m=24*k+21 := rfl
  have hT : 0<T := Nat.pow_pos (by decide)
  have hpow : 64*P≤T*T := by
    have hh : 2^(m+6)≤2^(b+b) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add,Nat.pow_add,show (2:Nat)^6=64 by decide] at hh
    change P*64≤T*T at hh
    rwa [Nat.mul_comm P 64] at hh
  change T*z<7*P at hz
  have hz' : 7*z<T := by
    have hh := Nat.mul_lt_mul_of_pos_left hz (by decide : 0<7)
    have h1 : T*(7*z)<49*P := by
      have hr : 7*(T*z)=T*(7*z) := by rw [←Nat.mul_assoc,Nat.mul_comm 7 T,Nat.mul_assoc]
      rw [hr,←Nat.mul_assoc 7 7 P] at hh
      exact hh
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 (by omega : 49*P≤T*T))
  have hL : L<T := by
    have hb' : k+14≤b := by omega
    have h := Nat.pow_le_pow_right (by decide : 0<2) hb'
    rw [Nat.pow_add,show (2:Nat)^14=16384 by decide] at h
    have hp := twoPow_ge k
    change 2^k*16384≤T at h
    dsimp [L]
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
  have hP : P=T*2^j := by
    change 2^scaleExp k=2^b*2^j
    rw [hj,Nat.pow_add]
  change 7*(3*T+1)*z=Q*P+126*k+300+21*b at he
  have heL : 7*(3*T+1)*z=Q*P+L := by
    rw [he]
    dsimp only [L]
    omega
  clear he
  have hE : T*(21*z)+7*z=T*(Q*2^j)+L := by
    rw [hP] at heL
    have hl : 7*(3*T+1)*z=T*(21*z)+7*z := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
      have h : 7*(3*T)*z=T*(21*z) := by
        rw [←Nat.mul_assoc 7 3]
        change 21*T*z=T*(21*z)
        rw [Nat.mul_comm 21 T,Nat.mul_assoc]
      rw [h]
    rw [hl] at heL
    have hr : Q*(T*2^j)=T*(Q*2^j) := by rw [←Nat.mul_assoc,Nat.mul_comm Q T,Nat.mul_assoc]
    rwa [hr] at heL
  have hrem := congrArg (fun x : Nat => x%T) hE
  have hzL : 7*z=L := by
    simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz',Nat.mod_eq_of_lt hL] using hrem
  have hc' : 21*z=Q*2^j := by
    rw [hzL] at hE
    have hmul : T*(21*z)=T*(Q*2^j) := by omega
    exact Nat.eq_of_mul_eq_mul_left hT hmul
  have hp := twoPow_mod3 j
  rcases hQ with rfl | rfl <;> rcases hp with hp | hp <;> omega

private theorem feeder_v_bounds {A V z W b k P : Nat}
    (ha : 7*A+42*k+58=16*P) (hp : 42*k+100<P)
    (hb : b≤24*k+21) (hV : A+4≤V ∧ V≤3*A+4)
    (hz : 2*z≤V) (he : 4*W+18+3*b=3*A+3*V+z) :
    5*P<2*W ∧ W<8*P := by omega

/-- For the single-Far dangerous family, a feeder with one Far and a
nonempty trailing High block has exactly the leading length m=24k+21.
The second anchor determines trailing parity, and the trailing length is
strictly less than (m+6)/2. Equal is excluded separately by the existing
root Phase6 theorem; here both remaining c=1 boundary types are handled. -/
theorem one_far_tail_feeder {k h b r c R : Nat} {kind : ResetKind}
    (hc : c=1∨c=2) (hr2 : r%2=0) (hbpos : 0<b)
    (hk : kind=.middleOdd ∨ kind=.farOne)
    (hdanger : 7*R+168*k+190=2^(24*k+27))
    (hepoch : Epoch (List.replicate h .high ++ [.far] ++ List.replicate b .high,kind) r c R) :
    kind=.middleOdd ∧ h=scaleExp k ∧ b%2=c%2 ∧ 2*b<scaleExp k+6 ∧
    ∃ z, 4≤z ∧ 2^b*z<7*2^scaleExp k ∧
      7*(3*2^b+1)*z=(if c=1 then 64 else 92)*2^scaleExp k+126*k+300+21*b ∧
      3*r+z+3*(scaleExp k+c+3)=4*(c+3)*2^scaleExp k := by
  rcases hepoch with ⟨A,D,hw,hr⟩
  obtain ⟨a0,d0,hw0,hw1⟩ := split_run hw
  obtain ⟨a,d,hwh,hfar,hA,hD⟩ := high_then_far_shape hw0
  have ⟨hd,hs⟩ := high_replicate_balances hwh
  have ⟨hd',hs'⟩ := high_replicate_balances hw1
  let m := scaleExp k
  let P := 2^m
  let z := d0+3
  let V := D+3
  let W := d+3
  have hz : 4≤z := by dsimp [z]; omega
  have hV : V=2^b*z := hd'
  have hW : W=2^h*(c+3) := hd
  have hzA : W=z+3*a := by dsimp [W,z]; omega
  have hX : A+V=4*a+6+z+b := by dsimp [V,z]; omega
  clear hD hfar hA hd hd' hs'
  have hsum : 4*W+18+3*b=3*A+3*V+z := by omega
  have hP : 42*k+100<P := scale_large k
  have hm : m=24*k+21 := rfl
  have hpow : 2^(24*k+27)=64*P := by
    have he : 24*k+27=m+6 := by rfl
    rw [he,Nat.pow_add]
    change P*64=64*P
    exact Nat.mul_comm P 64
  rw [hpow] at hdanger
  have hreset : R=4*A+6 ∧ A+4≤V ∧ V≤3*A+4 := by
    rcases hk with hk | hk <;> rw [hk] at hr <;> dsimp [V] <;> simp [Reset] at hr <;> omega
  have ha : 7*A+42*k+58=16*P := by omega
  have hVmax : V<7*P := by omega
  have htwo : 2*z≤V := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b by omega)
    have hh := Nat.mul_le_mul_right z h
    rw [←hV] at hh
    exact hh
  have hb : b≤m := by
    by_cases hlt : b≤m
    · exact hlt
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤b by omega)
      rw [Nat.pow_succ] at hp
      have hprod := Nat.mul_le_mul (show 2*P≤2^b by omega) hz
      change 2*P*4≤2^b*z at hprod
      rw [←hV] at hprod
      omega
  have hbnum : b≤24*k+21 := by omega
  have ⟨hWlo,hWhi⟩ := feeder_v_bounds ha hP hbnum ⟨hreset.2.1,hreset.2.2⟩ htwo hsum
  have hh : h=m := by
    by_cases hlt : h<m
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤m by omega)
      rw [Nat.pow_succ] at hp
      rcases hc with hc | hc <;> rw [hc] at hW <;> omega
    · by_cases hgt : m<h
      · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤h by omega)
        rw [Nat.pow_succ] at hp
        rcases hc with hc | hc <;> rw [hc] at hW <;> omega
      · omega
  have hW' : W=P*(c+3) := by rwa [hh] at hW
  have hWmax : W≤5*P := by rcases hc with hc | hc <;> rw [hc] at hW' <;> omega
  have hkind : kind=.middleOdd := by
    rcases hk with hk | hk
    · exact hk
    · rw [hk] at hr
      simp only [Reset] at hr
      have hfarV : V=3*A+4 := by dsimp [V]; omega
      have hcontra : 5*P<W := by omega
      omega
  have hA2 : A%2=0 := by omega
  have hV2 : V%2=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
    rw [hV,hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
    omega
  have hW2 : W%2=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤m by omega)
    rw [hW']
    change (2^m*(c+3))%2=0
    rw [hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
    omega
  have hpar : b%2=c%2 := by
    have hsum' : a+W=r+c+h+3 := by dsimp [W]; omega
    omega
  let Q := if c=1 then 64 else 92
  have hQ : Q=64 ∨ Q=92 := by rcases hc with hc | hc <;> simp [Q,hc]
  have hEq0 : 7*(3*V+z)=Q*P+126*k+300+21*b := by
    rcases hc with hc | hc <;> rw [hc] at hW' <;> simp [Q,hc] <;> omega
  have hEq : 7*(3*2^b+1)*z=Q*P+126*k+300+21*b := by
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←hV]
    exact hEq0
  have hzmax : 2^b*z<7*P := by rw [←hV]; exact hVmax
  have hbound := trailing_bound_num (show b≤scaleExp k from hb) hzmax hQ hEq
  have hrEq : 3*r+z+3*(m+c+3)=4*(c+3)*P := by
    have hs0 : a+W=r+c+h+3 := by dsimp [W]; omega
    have hm0 : 4*(c+3)*P=4*W := by rw [hW',Nat.mul_comm P (c+3),Nat.mul_assoc]
    omega
  exact ⟨hkind,hh,hpar,hbound,z,hz,hzmax,hEq,hrEq⟩

#print axioms split_run
#print axioms one_far_tail_feeder
end BB6.Agent31F321ResetHistory
