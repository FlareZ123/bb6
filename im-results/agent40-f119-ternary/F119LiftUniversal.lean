import F119LinearLift
namespace AffinePeriodLift

theorem invAux_mod (fuel r s : Nat) (a b z m : Int)
    (hf : s<fuel) (ha : (a*z)%m=(r:Int)%m) (hb : (b*z)%m=(s:Int)%m) :
    (invAux fuel r s a b*z)%m=(Nat.gcd r s : Int)%m := by
  induction fuel generalizing r s a b with
  | zero => omega
  | succ fuel ih =>
    rw [invAux]
    split
    · rename_i h
      subst s
      simpa using ha
    · rename_i h
      have hs : r%s < fuel := by
        have h1 := Nat.mod_lt r (show 0<s by omega)
        omega
      have hc : ((a-(r/s:Nat)*b)*z)%m=(r%s:Nat)%m := by
        rw [Int.sub_mul,Int.mul_assoc,Int.sub_emod,ha]
        rw [Int.mul_emod (r/s:Nat) (b*z) m, hb]
        rw [←Int.mul_emod,←Int.sub_emod]
        have he : (r:Int) - (r/s:Nat)*(s:Int)=(r%s:Nat) := by
          have h1 := Nat.mod_add_div' r s
          have h2 := congrArg (fun x : Nat => (x:Int)) h1
          simp only [Int.natCast_add, Int.natCast_mul] at h2
          omega
        rw [he]
      have hh := ih s (r%s) b (a-(r/s:Nat)*b) hs hb hc
      rw [hh]
      rw [Nat.gcd_comm s (r%s),←Nat.gcd_rec s r,Nat.gcd_comm s r]

theorem invMod_correct {c m : Nat} (hm : 0<m) (hg : Nat.gcd m c=1) :
    (invMod c m*c)%m=1%m := by
  have hh := invAux_mod (m+1) m (c%m) 0 1 c m
    (by have := Nat.mod_lt c hm; omega)
    (by simp) (by simp)
  have hg' : Nat.gcd m (c%m)=1 := by
    rw [Nat.gcd_comm m (c%m),←Nat.gcd_rec, hg]
  rw [hg'] at hh
  have hm' : (m:Int) ≠ 0 := by omega
  have hnon := Int.emod_nonneg (invAux (m+1) m (c%m) 0 1) hm'
  have hcast : (invMod c m : Int)=invAux (m+1) m (c%m) 0 1 % (m:Int) := by
    unfold invMod
    exact Int.toNat_of_nonneg hnon
  have hh' : (((invMod c m*c)%m:Nat):Int)=((1%m:Nat):Int) := by
    simp only [Int.natCast_emod,Int.natCast_mul,Int.natCast_one,hcast]
    calc
      _ = (invAux (m+1) m (c%m) 0 1 * (c:Int))%(m:Int) := by
        rw [Int.mul_emod,Int.mul_emod (invAux (m+1) m (c%m) 0 1) (c:Int)]
        simp
      _ = _ := hh
  exact Int.ofNat_inj.mp hh'

theorem linReady_of_pos {d c : Nat} (hd : 0<d) : LinReady d c := by
  unfold LinReady linDiv linPeriod linInverse
  have h := Nat.gcd_pos_of_pos_left c hd
  refine ⟨h,Nat.div_gcd_pos_of_pos_left c hd,?_,?_,?_⟩
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d c)).symm
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right d c)).symm
  · exact invMod_correct (Nat.div_gcd_pos_of_pos_left c hd) (Nat.gcd_div_gcd_div_gcd_of_pos_left hd)

#print axioms linReady_of_pos
end AffinePeriodLift
