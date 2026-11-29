import H045Return
namespace BB6Coverage.Agent44H045
open BB6Coverage Agent31Pump

/-- Strip the 2-adic factor of y, multiplying the odd coefficient by 3
    and flipping the head parity for each factor stripped. -/
def oddPhase (y p e : Nat) : Nat × Nat :=
  if y=0 ∨ y%2=1 then (p*y,e)
  else oddPhase (y/2) (3*p) (1-e)
termination_by y

def oddEnd (y p e c : Nat) : Option Section :=
  let (x,e') := oddPhase y p e
  if c=1 then none else some (.u (5+e'+3*(x-4)) (c-3))

theorem Path.join {z w : Section} {v : Option Section} (h : Path z (some w)) (g : Path w v) : Path z v := by
  generalize he : some w = u at h
  induction h with
  | one z => exact Path.more he.symm g
  | more h p ih => exact Path.more h (ih he)

/-- The complete odd-c phase is a finite path, even when its intermediate
    coordinates grow enormously. The final pair is computed solely by
    stripping the initial power of two. -/
theorem oddEnd_sound (a c y p : Nat) (ha : 3≤a) (hc : c%2=1)
    (hy : 0<y) (hp : p%2=1) (hrel : (a+a%2)/2+4=p*y) :
    Path (.u a c) (oddEnd y p (a%2) c) := by
  let n := (a+a%2)/2
  have hn : 2*n=a+a%2 := by dsimp [n]; omega
  by_cases hyo : y%2=1
  · have hpo : (p*y)%2=1 := by simp [Nat.mul_mod,hp,hyo]
    have hno : n%2=1 := by omega
    have h := uReturn_sound a c ha
    have h0 : c≠0 := by omega
    unfold oddEnd
    rw [oddPhase.eq_def]
    simp only [hyo,or_true,ite_true]
    have he : p*y-4=n := by omega
    rw [he]
    simpa [uReturn,h0,hc,n,show (a+a%2)/2%2≠0 by omega] using h
  · have hye : y%2=0 := by omega
    have hpe : (p*y)%2=0 := by simp [Nat.mul_mod,hye]
    have hne : n%2=0 := by omega
    let a' := 3+a%2+3*n
    have ha' : 3≤a' := by dsimp [a']; omega
    have he' : a'%2=1-a%2 := by dsimp [a']; omega
    have hrel' : 2*((a'+a'%2)/2+4)=3*(n+4) := by dsimp [a']; omega
    have hyy : y=2*(y/2) := by omega
    have hp' : (3*p)%2=1 := by simp [Nat.mul_mod,hp]
    have hr' : (a'+a'%2)/2+4=(3*p)*(y/2) := by
      have ht : 3*(n+4)=2*((3*p)*(y/2)) := calc
        3*(n+4) = 3*(p*y) := by rw [show n+4=p*y from hrel]
        _ = 3*(p*(2*(y/2))) := congrArg (fun t => 3*(p*t)) hyy
        _ = 2*((3*p)*(y/2)) := by ac_rfl
      omega
    have h : Path (.u a c) (some (.u a' c)) := by
      have h0 : c≠0 := by omega
      simpa [uReturn,h0,hc,show (a+a%2)/2%2=0 from hne,a',n] using uReturn_sound a c ha
    have g := oddEnd_sound a' c (y/2) (3*p) ha' hc (by omega) hp' hr'
    unfold oddEnd at g ⊢
    rw [oddPhase.eq_def]
    simp only [show y≠0 by omega,hyo,or_self,ite_false]
    rw [he'] at g
    exact h.join g
termination_by y

theorem oddReturn_sound (a c : Nat) (ha : 3≤a) (hc : c%2=1) :
    Path (.u a c) (oddEnd ((a+a%2)/2+4) 1 (a%2) c) :=
  oddEnd_sound a c _ 1 ha hc (by omega) rfl (by simp)

#print axioms oddReturn_sound
end BB6Coverage.Agent44H045
